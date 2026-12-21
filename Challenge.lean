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

/-- For inputs of arbitrary and possibly different lengths, the four readings
agree exactly when every common continuation yields the same total.
The continuation may be empty and its rows may contain unequal entries. -/
theorem readings_iff (xs ys : Rows) :
    readings xs = readings ys ↔
      ∀ zs, exhaustive (xs ++ zs) = exhaustive (ys ++ zs) := by
  sorry

/-- All integer one-row tests of the form `(z,z)` taken together can still
miss a difference in current totals. This only concerns removal of the
baseline from this protocol. -/
theorem Baseline.tests_alone_insufficient :
    ∃ xs ys : Rows, (∀ z, test xs z = test ys z) ∧ exhaustive xs ≠ exhaustive ys := by
  sorry

end Elastic.BranchSigned
