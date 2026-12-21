module

public import Init

/-!
# Four measurements characterize the continuation scores of signed queues

Each row is an ordered pair of integers. A history chooses one label in
each row. Its score adds the square of the sum on each nonempty contiguous
interval. Balances are signed, with no reflection at zero.

All scores below are **sums** over labeled histories, including duplicates.
Appending a row with equal entries still doubles the number of histories.
Each measurement starts from the same original rows.
-/

@[expose] public section

namespace Elastic.Choice

/-- Enumerate all labeled histories. Equal values in a row retain both labels. -/
def expand : List (Int × Int) → List (List Int)
  | [] => [[]]
  | (a,b) :: xs =>
    let ts := expand xs
    ts.map (a :: ·) ++ ts.map (b :: ·)

end Elastic.Choice

namespace Elastic.Signed

/-- Given the sums of the nonempty suffixes, update that list after appending
`x`. The extra zero allows the singleton suffix consisting only of `x`. -/
def next (x : Int) (qs : List Int) := (0 :: qs).map (fun q => q + x)

/-- Sum of squares, with one term per suffix. -/
def sq (qs : List Int) := (qs.map (fun q => q * q)).sum

/-- Process a continuation starting with the current suffix sums `qs`.
Starting at `[]`, every nonempty interval is counted once at its right end. -/
def slow (qs : List Int) : List Int → Int
  | [] => 0
  | x :: xs =>
    let rs := next x qs
    sq rs + slow rs xs

end Elastic.Signed

namespace Elastic.BranchSigned

/-- A finite list of binary choices, with integer magnitudes of either sign. -/
abbrev Rows := List (Int × Int)

/-- Total score of all labeled histories. -/
def exhaustive (xs : Rows) : Int :=
  ((Choice.expand xs).map (Signed.slow [])).sum

/-- Append one row whose two entries both equal `z`, then take the total. -/
def test (xs : Rows) (z : Int) := exhaustive (xs ++ [(z,z)])

/-- The current total and three independent one-row tests. -/
def readings (xs : Rows) : Int × Int × Int × Int :=
  (exhaustive xs, test xs 0, test xs 1, test xs (-1))

/-! ## Tracking the first two moments of the suffix sums

The proof is by an integer recurrence. At length `k`, `s` is twice the average
sum of suffix sums, `e` is four times the average sum of squared suffix sums,
and `a` is four times the average total. All averages are over labeled histories.
The recurrence is justified by first evaluating a single history and then
merging sibling states, a relation preserved by all continuations.
-/

open Elastic.Choice

/-- Shift each suffix sum by `x` and include the new singleton suffix. -/
theorem next_moments (qs : List Int) (x : Int) :
    (Signed.next x qs).sum = qs.sum + (qs.length+1 : Int)*x ∧
    Signed.sq (Signed.next x qs) =
      Signed.sq qs + 2*x*qs.sum + (qs.length+1 : Int)*x*x := by
  have shift (l : List Int) :
      (l.map (fun q => q+x)).sum = l.sum + (l.length : Int)*x ∧
      Signed.sq (l.map (fun q => q+x)) =
        Signed.sq l + 2*x*l.sum + (l.length : Int)*x*x := by
    induction l with
    | nil => simp [Signed.sq]
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add]
      constructor
      · rw [ih.1]
        grind only
      · unfold Signed.sq at *
        simp only [List.map_cons, List.sum_cons]
        rw [ih.2]
        grind only
  simpa [Signed.next, Signed.sq] using shift (0 :: qs)

structure State where
  k : Nat
  s : Int
  e : Int
  a : Int

def init : State := ⟨0,0,0,0⟩

def step (st : State) (r : Int × Int) : State :=
  let u := r.1 + r.2
  let v := r.1 - r.2
  let i := (st.k : Int) + 1
  let e := st.e + 2*u*st.s + i*(u*u + v*v)
  ⟨st.k + 1, st.s + i*u, e, st.a + e⟩

def scan (st : State) : Rows → State
  | [] => st
  | r :: rs => scan (step st r) rs

theorem count (st : State) (xs : Rows) : (scan st xs).k = st.k + xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    rw [scan, ih, List.length_cons]
    simp only [step]
    omega

theorem scan_append (st : State) (xs ys : Rows) :
    scan st (xs ++ ys) = scan (scan st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (step st x)

def Mid (l r m : State) : Prop :=
  l.k = m.k ∧ r.k = m.k ∧ l.s+r.s = 2*m.s ∧ l.e+r.e = 2*m.e ∧ l.a+r.a = 2*m.a

/-- The two possible next states have the merged state as their midpoint. -/
theorem siblings (st : State) (a b : Int) :
    Mid (step st (a,a)) (step st (b,b)) (step st (a,b)) := by
  unfold Mid step
  exact ⟨rfl, rfl, by grind only, by grind only, by grind only⟩

theorem together {l r m : State} (h : Mid l r m) (x : Int × Int) :
    Mid (step l x) (step r x) (step m x) := by
  obtain ⟨hl,hr,hs,he,ha⟩ := h
  simp only [Mid, step, hl, hr]
  rw [show r.s = 2*m.s-l.s by omega, show r.e = 2*m.e-l.e by omega,
    show r.a = 2*m.a-l.a by omega]
  exact ⟨trivial,trivial,by grind only,by grind only,by grind only⟩

theorem future {l r m : State} (h : Mid l r m) (xs : Rows) :
    Mid (scan l xs) (scan r xs) (scan m xs) := by
  induction xs generalizing l r m with
  | nil => exact h
  | cons x xs ih => exact ih (together h x)

def diagonal (xs : List Int) : Rows := xs.map (fun x => (x,x))

theorem collapse (st : State) (xs : Rows) :
    ((expand xs).map (fun p => (scan st (diagonal p)).a)).sum =
    2^xs.length * (scan st xs).a := by
  induction xs generalizing st with
  | nil => simp [expand, diagonal, scan]
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    simp only [expand, List.map_append, List.map_map, Function.comp_def, List.sum_append,
      diagonal, List.map_cons, scan, List.length_cons] at *
    rw [ih, ih, ← Int.mul_add]
    have h := (future (siblings st a b) xs).2.2.2.2
    rw [h, Int.pow_succ]
    grind only

theorem deterministic (xs qs : List Int) (st : State)
    (hk : st.k = qs.length) (hs : st.s = 2 * qs.sum) (he : st.e = 4 * Signed.sq qs) :
    (scan st (diagonal xs)).a = st.a + 4 * Signed.slow qs xs := by
  induction xs generalizing qs st with
  | nil => simp [scan, Signed.slow, diagonal]
  | cons x xs ih =>
    let v := Signed.next x qs
    obtain ⟨h₁,h₂⟩ := next_moments qs x
    have hk' : (step st (x,x)).k = v.length := by simp [step, v, Signed.next, hk]
    have hs' : (step st (x,x)).s = 2 * v.sum := by
      simp only [v, step, h₁, hk, hs]
      grind only
    have he' : (step st (x,x)).e = 4 * Signed.sq v := by
      simp only [v, step, h₂, hk, hs, he]
      grind only
    have ha' : (step st (x,x)).a = st.a + 4 * Signed.sq v := by rw [← he']; rfl
    rw [show diagonal (x::xs) = (x,x)::diagonal xs from rfl,scan,
      ih v _ hk' hs' he', ha', Signed.slow]
    unfold v
    grind only

/-- The merged recurrence gives the original observable under exact scaling. -/
theorem normalized_eq (xs : Rows) :
    (2:Int)^xs.length * (scan init xs).a = 4 * exhaustive xs := by
  have h (p : List Int) : (scan init (diagonal p)).a = 4 * Signed.slow [] p := by
    simpa [init] using deterministic p [] init rfl (by simp [init]) (by simp [init, Signed.sq])
  rw [← collapse]
  simp only [h, exhaustive]
  generalize expand xs = l
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Int.mul_add]

/-! ## Recovering the state from the readings -/

theorem test_formula (xs : Rows) (z : Int) :
    4*test xs z = 2^(xs.length+1) * ((scan init xs).a + (scan init xs).e +
      4*z*(scan init xs).s + 4*((xs.length:Int)+1)*z^2) := by
  rw [test, ← normalized_eq, scan_append, List.length_append,List.length_singleton,
    scan,scan]
  simp only [step, count, init, Nat.zero_add]
  grind only

def bend (k : Nat) : Int := 2^(k+2)*((k:Int)+1)

/-- A second difference recovers a strictly increasing function of row count. -/
theorem curvature (xs : Rows) :
    test xs 1 + test xs (-1) - 2*test xs 0 = bend xs.length := by
  have h := test_formula xs 1
  have k := test_formula xs (-1)
  have t := test_formula xs 0
  rw [bend, Int.pow_succ (2:Int) (xs.length+1)]
  grind only

theorem bend_lt {j k : Nat} (h : j < k) : bend j < bend k := by
  have succ (n : Nat) : bend n < bend (n+1) := by
    unfold bend
    rw [show n+1+2 = n+2+1 by omega, Int.pow_succ (2:Int) (n+2), Int.mul_assoc]
    apply Int.mul_lt_mul_of_pos_left _ (Int.pow_pos (by decide))
    omega
  induction h with
  | refl => exact succ _
  | step _ ih => exact Int.lt_trans ih (succ _)

theorem reconstruct_state {xs ys : Rows} (h : readings xs = readings ys) :
    scan init xs = scan init ys := by
  simp only [readings,Prod.mk.injEq] at h
  obtain ⟨ha,h₀,h₁,hm⟩ := h
  have hn : xs.length = ys.length := by
    have hb : bend xs.length = bend ys.length := by
      rw [← curvature,← curvature,h₀,h₁,hm]
    have hlt : ¬xs.length < ys.length := fun hlt => (Int.ne_of_lt (bend_lt hlt)) hb
    have hgt : ¬ys.length < xs.length := fun hgt => (Int.ne_of_lt (bend_lt hgt)) hb.symm
    omega
  have pos (k : Nat) : (2:Int)^k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have heq : (scan init xs).a = (scan init ys).a := by
    have g := normalized_eq xs
    rw [ha,hn,← normalized_eq] at g
    exact Int.eq_of_mul_eq_mul_left (pos _) g
  have he : (scan init xs).e = (scan init ys).e := by
    have g := test_formula xs 0
    rw [h₀,test_formula,hn,heq] at g
    have q := Int.eq_of_mul_eq_mul_left (pos _) g
    grind only
  have hs : (scan init xs).s = (scan init ys).s := by
    have g := test_formula xs 1
    rw [h₁,test_formula,hn,heq,he] at g
    have q := Int.eq_of_mul_eq_mul_left (pos _) g
    grind only
  have hk : (scan init xs).k = (scan init ys).k := by rw [count,count,hn]
  generalize scan init xs = u, scan init ys = v at heq he hs hk ⊢
  cases u
  cases v
  exact State.mk.injEq .. |>.mpr ⟨hk,hs,he,heq⟩

/-- Equality of readings is exactly equality of scores on all continuations. -/
theorem readings_iff (xs ys : Rows) :
    readings xs = readings ys ↔
      ∀ zs, exhaustive (xs ++ zs) = exhaustive (ys ++ zs) := by
  constructor
  · intro h zs
    apply Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
    have heq := reconstruct_state h
    have hn := congrArg State.k heq
    simp [count,init] at hn
    rw [← normalized_eq, ← normalized_eq, scan_append, scan_append, heq,
      List.length_append,List.length_append,hn]
  · intro h
    have h₀ : exhaustive xs = exhaustive ys := by simpa using h []
    rw [readings, readings, test,test,test,test,test,test,h₀,h,h,h]

namespace Baseline

def leftPlan : Rows := [(1,1),(0,0),(-1,1)]
def rightPlan : Rows := [(1,1),(-1,1),(0,0)]

theorem different_totals : exhaustive leftPlan = 48 ∧ exhaustive rightPlan = 56 := by
  decide

theorem same_tests (z : Int) : test leftPlan z = test rightPlan z := by
  have h₁ := test_formula leftPlan z
  have h₂ := test_formula rightPlan z
  change 4 * test leftPlan z = 2^(3+1) * (24 + 16 + 4*z*2 + 4*(3+1)*z^2) at h₁
  change 4 * test rightPlan z = 2^(3+1) * (28 + 12 + 4*z*2 + 4*(3+1)*z^2) at h₂
  grind only

theorem tests_alone_insufficient :
    ∃ xs ys : Rows, (∀ z, test xs z = test ys z) ∧ exhaustive xs ≠ exhaustive ys := by
  refine ⟨leftPlan, rightPlan, same_tests, ?_⟩
  rw [different_totals.1, different_totals.2]
  decide

end Baseline
end Elastic.BranchSigned
