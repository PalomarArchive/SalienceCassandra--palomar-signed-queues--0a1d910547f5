# Which continuations distinguish signed queues?

Each row offers two labeled integer increments. For every choice history, square the sum over each nonempty contiguous interval. Add those squares over all intervals and histories to obtain the total $T$. Both labels count even when their increments coincide.

Consider the infinite table

$$
H(x,w)=T(xw),
$$

where $x$ is a prefix of rows and $w$ is any finite continuation, including the empty one. A row of this table describes all future scores for one prefix. Can a reader distinguish any two unequal rows by inspecting the same few columns, without knowing either prefix length?

## Four specified columns

Write $R_x(z)$ for the score after appending the single row $(z,z)$ to $x$. The theorem `readings_iff` establishes that equality of

$$
\big(T(x),R_x(0),R_x(1),R_x(-1)\big)
$$

is equivalent to equality of the entire rows of $H$. This includes continuations of arbitrary length with unequal alternatives at any position. Distinct prefixes can still have identical future scores. Swapping the two labels in a row is one example.

Evaluations at three distinct points determine a quadratic by classical interpolation [1, §2]. Here the one-row response is quadratic, and its second difference at zero is $2^{n+2}(n+1)$ for a prefix of length $n$. Strict increase lets us recover the unknown length. Interpolation alone leaves open whether longer continuations can reveal additional information.

The companion theorem `Baseline.tests_alone_insufficient` shows that even access to $R_x(z)$ for every integer $z$ can miss the current total. The prefixes

$$
((1,1),(0,0),(-1,1))\quad\text{and}\quad ((1,1),(-1,1),(0,0))
$$

both give $160+32z+64z^2$. Their current totals are 48 and 56. Appending two zero rows gives 448 and 416, so a nonempty continuation can also separate them. This example establishes the need for the baseline in this protocol. Minimality across other designs remains open here.

## Relation to weighted automata and predictive states

The table above uses the Hankel construction from weighted automata [2, §4]. For a finite alphabet and a series over a field, a column basis determines every other column by linear combination. Our alphabet consists of all integer pairs. The question here concerns **separation of rows** by prescribed columns.

A numerical illustration shows the difference. Consider the empty prefix and the prefix consisting of one zero row. Their readings are $(0,0,2,2)$ and $(0,0,8,8)$. The second vector is four times the first. Yet appending $(0,0)$ followed by $(1,1)$ gives 8 and 24. In each resulting history only the windows ending at the final 1 contribute. There are two such windows in each of four histories, then three in each of eight. A fixed linear combination of the readings would have given 8 and 32. This illustration is outside the submitted Lean claims.

Rudary and Singh [3, §1] study nonlinear predictive representations of controlled systems using tests about future observations. Here the observations are exact integer totals. The relevant comparison for researchers in automata and observability is how much a restricted family of short tests can determine when nonlinear recovery is allowed.

These references provide background. Historical priority for the stated results is unknown.

## References

1. Jean-Paul Berrut and Lloyd N. Trefethen. [Barycentric Lagrange Interpolation](https://doi.org/10.1137/S0036144502417715). *SIAM Review* 46(3), 501–517 (2004).
2. Stefan Kiefer. [Notes on Equivalence and Minimization of Weighted Automata](https://arxiv.org/abs/2009.01217). arXiv:2009.01217 (2020).
3. Matthew R. Rudary and Satinder P. Singh. [A Nonlinear Predictive State Representation](https://papers.neurips.cc/paper_files/paper/2003/hash/72e6d3238361fe70f22fb0ac624a7072-Abstract.html). *Advances in Neural Information Processing Systems* 16 (NIPS 2003).
