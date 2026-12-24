# What the agreement floors establish

**A Paper Ripper review of Noah Erlwein’s *One equator, three axes***

Manuscript dated 30 November 2026 · December 1 repository edition

The strongest new result is a sharp answer to a two-copy question. Prepare two independent copies of the same pure state in complex dimension six. Choose one of three mutually unbiased measurements uniformly and apply it to both copies. How rarely can the outcomes match? In the paper’s continuous family, the lowest possible match probability is **17.0791%** to four decimal places. For the isolated triple that minimum rises to **17.9588%**. The certificates support both the lower bounds and their attainment. I found no contradiction in those results. [Manuscript][paper] · [Family theorem][family] · [Isolated theorem][wall]

| Measurement triple | Minimum match probability | Minimizing rays |
| --- | ---: | ---: |
| Weakest in the family | 17.0791% | 12 |
| Family center | 17.4612% | 36 |
| Strongest in the family | 17.7559% | 24 |
| Isolated Fourier triple | 17.9588% | 72 |

Two preparations that differ only by a common phase count as one ray. Each row minimizes over **all** pure states for its stated measurements. Every value between the first and third rows occurs as the floor of some family member. Extending the list to *every* complex triple uses an external classification. The separate quaternionic result constructs four bases and excludes specific ways to extend them. Whether three mutually orthogonal rays unbiased to that quartet exist anywhere remains open. [Complex corollary][all] · [Quaternionic conclusions][qscope]

**Three changes for the next edition**

1. Change the supplement’s “all 96 exceptional phase cases” to **“96 specified phase pairs, 24 on each of four curves.”** Proposition 9.4 and the last paragraph of the paper already give the precise scope. [Supplement, line 15][quick] · [Proposition 9.4][phase]
2. Report sampling variation after the opening’s 1,667-versus-1,708 comparison. With 10,000 independent pairs, a one-sided 5% match-count test detects the weakest floor only about **29%** of the time. The expected counts in the paper are correct. [Opening][opening]
3. Put the Git LFS step next to the first replay command. A pointer-only checkout fails even on the center job because the launcher hashes the 185 MB family-minimum archive before choosing jobs. The standalone center proof already provides a smaller entry point. [Launcher][launcher] · [Replay guide][quick]

<!-- page break -->

## Where the sharp bounds come from

**The family.** For a fixed triple, the proof needs a state attaining the floor and a lower bound on every state. Optimizing that floor over triples adds a second quantifier. For the weakest endpoint, 190 vertex certificates and derivative bounds cover the inner disk. In the rest of the sector the exterior certificate bounds every state strictly above the proposed minimum on 2,518 terminal squares. Local estimates handle the remaining 88 and identify the equality rays. At the strongest endpoint, one trial state per exterior cell is enough to bound each triple’s *minimum from above*. The 787-cell cover and a local comparison close that side. At the tip itself the certificate bounds every state from below and finds the 24 minimizers. Continuity of the minimum on the connected parameter domain fills the interval between the endpoints. [Minimum][low] · [Maximum][high]

**The center.** The earlier exact state attains the proposed score and is stationary. Another state could still have had a lower match probability. The December proof certifies a positive Gram representation after a bounded correction. The proposed reduced blocks have least eigenvalue above $1/512$. The correction is below $2.82\times10^{-8}$. The resulting identity gives a bound on every pure state. Identifying all states at equality takes a further argument. Evaluation on the 36 orbit points leaves 20 cubics vanishing there. Their multiples span the full 90-dimensional space of quartics vanishing there, which rules out a 37th minimizing ray by interpolation. The integer-only conditioning run and the earlier guarded floating-point conditioning run gave the same exact correction bound and count. Both executions used the author’s proof code. [Theorem 3.2 and proof][center]

**The isolated triple.** The attaining vector has the same multiset of six probabilities in every setting. Substitution of the three printed values, each repeated twice, gives total probability one and collision probability $(24-\sqrt6)/120$ exactly. The deposited Gram calculation separately matches 10,860 coefficients, annihilates 71 kernel columns and proves positivity on the 370-dimensional complement. Together these steps give sharpness. For the count, distinct reductions of 72 symmetry images give *at least* 72 rays. A rank calculation bounds the dimension in bidegree $(3,2)$ by $1176-1104=72$. Full rank after setting $x_0=0$ propagates that upper bound to higher degrees, where distinct physical points can be separated by interpolation. This last step is why there are exactly 72. [Sharp bound][wall] · [Equality orbit][orbit]

**Which step uses the classification?** Corollary 7.2 takes the union of the family interval and the isolated value. Cárdenes Wuttig and Tindall’s Theorem 3(3) gives precisely the two classes. Their Supplemental Proposition S.7 identifies the finite coverage obligation. Jaswal offers a second route through Theorems 1.2 and 9.8, with the execution and arithmetic hypotheses in Appendix A.1. Either route can supply exhaustiveness. The family computation itself also uses Jaswal’s analytic construction and root-ordering equivalences. I matched these passages to Noah’s uses. Neither external classification certificate was replayed here. Thus 17.85% is excluded as a *floor* on the classification terms. An individual preparation can realize that rate by continuity between a minimizing state and a basis vector in the weakest triple. [Corollary 7.2][all] · [Cárdenes Wuttig–Tindall][ct] · [Jaswal][jaswal]

<!-- page break -->

## What a quaternionic exclusion rules out

The quartet lives in a **right quaternionic** space. Multiplication order matters. The finite Gram calculation checks the six basis pairs, each with 36 squared overlaps of $1/6$ after normalization. As a negative control, repeating an axis gives a particular unnormalized squared overlap of 192 where 96 is required. The archived Lean file verifies positive squared lengths, the within-basis Gram identity and the between-basis norm identity without axioms reported by Lean. Its repeated-axis control uses *propext*. These statements concern the explicit quartet. The December extension arguments use other certificates. [Quartet and fixed pair][quartet]

| Set of rays | What the paper excludes |
| --- | --- |
| The exhibited orthogonal pair | Any third ray anywhere that is unbiased to the quartet and orthogonal to both members. |
| The 384 certified isolated rays | Two of them in any orthogonal triple of unbiased rays, even if its third ray lies outside the known set. |
| The union of those rays and eight circles | Every orthogonal triple entirely within that union. An explicit pair attains size two. |
| The eight two-phase families of orthogonal circle pairs | Extension on the complement of a possible algebraic exceptional set of dimension at most one on each torus. A separate check excludes 96 particular phase pairs. |

The isolated-ray screen examined all $384\cdot383/2=73{,}536$ unordered pairs. Of these, **816 were candidates** after the first screen. The next argument eliminates a third ray for 624 by a quadratic rank test and 192 by a cubic trace bound. The 192 sign-flip checks overlap the first group. Counting them again would overstate coverage. Three regenerated witness files had different hashes on this machine. The two input hashes matched, the same 816 candidates were recovered, and the largest certified cubic upper bound was $9896834713/6250000000000<1/8$, the strict threshold used in Lemma 9.2. The changed output bytes therefore leave this exclusion intact. [Theorem 9.1 and Lemma 9.2][pairs]

For the circles, the proof exhibits a rank minor nonzero at $(1,1)$ on each phase torus. Its numerator and denominators can fail on a lower-dimensional set. The four curves $v=iu$ receive a separate finite check at 24 roots of unity apiece. To see why interpolation from those samples would need another argument, the trigonometric polynomial $(1+\operatorname{Re}(u^{24}))/2$ equals one at all 24 roots yet vanishes at $u=e^{i\pi/24}$. This example tests the inference from samples. The generic rank proof stands independently. The untested phases, the exact exceptional locus and extension to a fifth basis remain open. [Proposition 9.4 and final paragraph][phase]

<!-- page break -->

## What 10,000 pairs would tell a reader

For outcome probabilities $p_{Bj}$, independent copies measured in the same setting match with probability $\sum_j p_{Bj}^2$. Uniform choice of setting averages that quantity over three bases. Purity matters. In the isolated settings the rank-two state $(I_2/2)\otimes ee^*$, with $e$ from the unused qutrit basis, gives six probabilities of $1/6$ in every setting. Its match rate is $1/6$. This is an explicit counterexample to extending the pure-state floor to all preparations. A source emitting correlated copies would also require a joint probability model. [Corollary 4.2 and mixed-state example][mixed]

There is a separate positive result at $2/9$. For a pure state whose qutrit marginal is uniform in the three named bases, Proposition 5.1 gives that match probability for *every* Schmidt weight. The conditional qubit directions form three equilateral triangles with a common pole. Their common second moment has trace three. Summing along the three orthogonal measurement axes therefore gives the same agreement at every latitude. [Proposition 5.1][qutrit]

The paper’s introductory counts are expectations. To put them on an experimental scale, suppose the 10,000 trials are independent, identically prepared and each uses a fresh uniformly chosen setting. Then the number of matches is binomial. Under the fair baseline its mean is 1,666.67 and its standard deviation is 37.27. The weakest pure-state floor shifts the mean to 1,707.91, about 1.11 baseline standard deviations away. Rejecting the fair baseline at **1,729 or more** is the least conservative nonrandomized upper-tail cutoff of size at most 5%.

| Actual match probability | Expected matches | Chance of reaching 1,729 |
| --- | ---: | ---: |
| Fair baseline, $1/6$ | 1,666.67 | 4.91% |
| Weakest family floor | 1,707.91 | 29.15% |
| Isolated floor | 1,795.88 | 96.09% |

The opening could add “In 10,000 independent pairs, the fair baseline has a standard deviation of about 37 matches.” The test above is a review calculation under explicit sampling terms. The figures describe the proposed experiment. [Opening][opening]

**Evidence behind the verdict.** The retained full replay passed all ten jobs on the identical December source tree. Fresh checks verified the 28 manifest payloads, the integer-only center result and the archived quartet Lean file. Separate review code checked the exact probability profile, both score conversions, the binomial tails and deliberate failures. The case guide records revisions, commands and the external inputs. The 14 numbered results and the external classification each have an entry in the accompanying claim graph.

[paper]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes.pdf
[family]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex#L15-L35
[low]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex#L134-L215
[high]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex#L218-L353
[wall]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.tex#L146-L177
[all]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex#L465-L484
[phase]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/quaternion-extension.tex#L206-L251
[qscope]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/quaternion-extension.tex#L185-L251
[center]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex#L356-L463
[orbit]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/isolated-orbit.tex#L7-L81
[pairs]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/quaternion-extension.tex#L23-L150
[qutrit]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.tex#L214-L263
[mixed]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.tex#L159-L201
[opening]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/opening.tex#L11-L41
[quartet]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.tex#L354-L448
[quick]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_verification/README.md#L3-L21
[launcher]: https://github.com/dbccpage/omega_codex/blob/db62c36ccd60012ff346a007d430b50f1bc080ac/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_verification/verify.py#L203-L212
[ct]: https://arxiv.org/pdf/2611.06917v1
[jaswal]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf
