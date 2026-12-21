# Signed queues and three-test reconstruction

**Can four totals tell whether two inputs will always give the same score?** Yes, even when their lengths are unknown.

Each row offers two integers. Choose one label per row. For each resulting history, add up the increments in every nonempty contiguous window, square each sum and add the squares. Sum over all histories to obtain $T$. A negative balance carries forward. Equal alternatives still count twice. The empty input has one empty history and total zero.

## Two results

Let $R(z)$ be the total after appending one row $(z,z)$ to a fresh copy of the input. [Challenge.lean](Challenge.lean) states both results using this direct enumeration.

1. **Four totals characterize future behavior.** Two finite inputs agree on $T,R(0),R(1),R(-1)$ exactly when their totals agree after every common finite continuation. This includes the empty continuation and rows with unequal alternatives.
2. **The baseline matters.** Even knowing $R(z)$ for every integer $z$ can leave $T$ undetermined. The two inputs below share the entire response $160+32z+64z^2$.

| Rows | Current total | Append $(0,0)$ | Append $(1,1)$ | Append $(-1,-1)$ |
|---|---:|---:|---:|---:|
| $(1,1),(0,0),(-1,1)$ | 48 | 160 | 256 | 192 |
| $(1,1),(-1,1),(0,0)$ | 56 | 160 | 256 | 192 |

The conclusions concern exact scores. Several inputs can have identical future behavior. Whether a different measurement protocol can use fewer totals is outside these claims.

## Why three short tests reach arbitrary continuations

[Solution.lean](Solution.lean) tracks the row count, two scaled averages of suffix statistics and a scaled average of the accumulated score. The suffix statistics are the sum of suffix balances and the sum of their squares. Extending every balance by the same increment updates both using just these totals and the count. The two possible successor states have a midpoint that remains their midpoint after any common continuation. This permits merging branches while preserving the aggregate score.

For $n$ rows, the second difference $R(1)+R(-1)-2R(0)=2^{n+2}(n+1)$ determines $n$ by strict increase. With this length, $T$ fixes the accumulated score coordinate, $R(0)$ fixes the squared suffix coordinate and $R(1)$ fixes the remaining one. Equal recovered states evolve identically. The converse follows by testing the empty continuation and the three single rows. The counterexample uses exact evaluation of the two current totals and an algebraic identity valid for every integer probe.

## Research context

Quadratic interpolation determines the one-row response from three points [1]. The additional question is whether those short tests and the current score distinguish entire rows of the Hankel table $H(x,w)=T(xw)$, with prefix $x$ and continuation $w$. Kiefer [2] describes reconstruction by a linear column basis for finite alphabets. Here the alphabet includes all integer pairs.

The four columns distinguish rows even though they cannot express every continuation score linearly. For example, the empty prefix and the prefix consisting of $(0,0)$ have readings $(0,0,2,2)$ and $(0,0,8,8)$, a factor of four. Appending $(0,0),(1,1)$ to each gives 8 and 24, a factor of three. [CONTEXT.md](CONTEXT.md) explains the arithmetic of this illustration, which is separate from the Lean claims.

Researchers studying observability and predictive state representations [3] may recognize the question of recovering long-term behavior from restricted tests. The observations here are exact integer totals. Historical priority remains unknown.

1. J.-P. Berrut and L. N. Trefethen, [Barycentric Lagrange Interpolation](https://doi.org/10.1137/S0036144502417715), §2 (2004).
2. S. Kiefer, [Notes on Equivalence and Minimization of Weighted Automata](https://arxiv.org/abs/2009.01217), §4 (2020).
3. M. R. Rudary and S. P. Singh, [A Nonlinear Predictive State Representation](https://papers.neurips.cc/paper_files/paper/2003/hash/72e6d3238361fe70f22fb0ac624a7072-Abstract.html), §1 (2003).

## Reproduce

Use Lean 4.37.1 and Lake. The two modules import only Lean’s `Init`. The comparison script requires Linux, Python 3 and Bubblewrap with user namespaces enabled.

```bash
bash scripts/verify-comparator.sh
```

For a build alone, run `lake build`.

The two `sorry` placeholders in the Challenge are intentional. [comparator.json](comparator.json) selects `Elastic.BranchSigned.readings_iff` and `Elastic.BranchSigned.Baseline.tests_alone_insufficient`. The Solution supplies both proofs with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and review

Cassandra Gustafson directed the research in natural language and selected these results. ChatGPT and Codex generated the mathematical arguments, formal proofs, implementation and exposition. No independent human review is claimed.

This self-contained edition adapts Gustafson’s private research note *Signed queues and three-test reconstruction* (20 December 2026, pp. 1–2) and its earlier Lean 4.19 development. [formalization.yaml](formalization.yaml) records the private source revision, the statement correspondence and the role of automation. Rebuilding needs no access to the earlier repository.

This edition uses the [Apache License 2.0](LICENSE).
