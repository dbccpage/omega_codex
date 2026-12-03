# Mutually unbiased bases in dimension six: agreement, symmetry and finite certificates

**Working synthesis · 1 December 2026**

## Abstract

Two tasks on six-dimensional measurement bases use much of the same mathematics. One asks how uniformly a pure state can read across three specified measurements. The other asks which triples exist and whether any can extend to a fourth basis. We bring the two tasks together using Noah Erlwein’s original wall and December agreement certificates, the Omega extension and Jeremy Carroll’s MUB(6) archive. We give an exact tolerance for a nearly unbiased fourth vector conditional on a supplied agreement floor. We also reconstruct the two-circulant Fourier-character identity credited to Carroll in Jaswal’s Proposition 9.12(b) and make explicit its odd-dilation consequence. Rust and Lean also check Erlwein’s four quaternionic bases directly from their defining entries. The exhaustive classification enters through the two external computer-assisted papers examined in the accompanying reviews. [Claim ledger](paper_claim_ledger.md) · [Sources, changes and implementation plan](paper_change_log.md)

## 1. The measurements and the four research programs

Two orthonormal bases $B,D$ of $\mathbb C^6$ are mutually unbiased when $|\langle b,d\rangle|^2=1/6$ for every cross pair. An order-six complex Hadamard $H$ in this paper has unit-modulus entries and $H^*H=6I$. Its basis columns are $H/\sqrt6$. Equivalence of a triple permits a **common** unitary, rephasing and relabelling each basis, and permutation of the settings. Applying independent ambient unitaries to different settings can change their transition matrices.

| Research program | What enters this paper |
| --- | --- |
| [Original invariant systems][original] | An attaining state and a positive-semidefinite polynomial certificate for the isolated product triple $T_0$. The early $T_1$ witness supplies attainment at the center. |
| [Omega extension][extension] | Native cyclotomic and interval replays, a restricted vector cover, prime-power controls, and a dimension-ten search with a corrected stabilizer analysis. |
| [December agreement study][december] | Sharp floors along the continuous family, equality-ray counts, and a separate right-quaternionic construction with extension obstructions. |
| [Carroll’s MUB(6) archive][archive] | Exact matrix and character tests, transports, an atlas of candidate covers, and a ledger identifying the global premises still to be supplied by the local program. |

The two November classification papers below are outside these four programs. Both distinguish the continuous triplets from an isolated class. This is the missing implication when we pass from a computation on named triples to a statement about every complex triple. A local archive entry marked open describes the local evidence at that edition. Each external theorem retains its arithmetic and coverage terms. [Jaswal dissection](../product_paper_ripper/mub6_classification/jaswal/5_dissection.md) · [Cárdenes Wuttig–Tindall dissection](../product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/5_dissection.md)

## 2. The match probability and its extrema

Prepare two independent copies of the same normalized pure state $v$. Choose one of the triple’s three settings uniformly and measure both copies in it. With $p_{Bj}=|\langle b_j,v\rangle|^2$, the match probability and the floor of that triple are

$$
 C_T(v)=\tfrac13\sum_{B,j}p_{Bj}^2,\qquad m(T)=\min_{\|v\|=1}C_T(v).
$$

Because each row sums to one, $3(C_T-1/6)=\sum_{B,j}(p_{Bj}-1/6)^2$. The normalized wall score used for the isolated benchmark is $f=(8-18C_T)/5$. Hence maximizing that score minimizes agreement. Attainment, a global lower bound for one triple, and a cover over triples are three different proof steps.

| Triple | Sharp floor | Distinct minimizing rays |
| --- | --- | ---: |
| Weakest continuous-family member | $0.17079113398914560 < E_- < 0.17079113398914562$ | 12 |
| Center, $T_1$ | $(861-38\sqrt3)/4554$ | 36 |
| Strongest continuous-family member | $0.17755863007573567 < E_+ < 0.17755863007573569$ | 24 |
| Isolated Fourier triple, $T_0$ | $(24-\sqrt6)/120$ | 72 |

At $T_0$, the equality witness and the polynomial Gram certificate prove opposite sides of the same sharp value. At the center, the original stationary witness could coexist with a better state. The December correction to the positive Gram form closes that possibility, and the equality-ideal calculation rules out a 37th minimizing ray. Omega reconstructs the deposited witness in its exact number field and checks the target value and first derivatives on all 36 symmetry images. At the split primes 1009 and 1033 the clock-invariant jet has 132 rows and 1,048 columns, both residue ranks are 132, and the kernel dimension is 916. The same specialization produces 36 projective rays. Cubic evaluation on those rays has rank 36, so the vanishing cubics have dimension 20, and their products with the six coordinates have quartic rank 90 inside a 126-dimensional space. A nonzero residue minor lifts the rank to characteristic zero. Products of vanishing cubics have zero first jet. The bound on the 916th singular value makes their coefficient map onto the jet kernel, which contains the target. The exact correction then preserves positivity in all six blocks of Erlwein’s certificate. [Center Gram replay](../../code/rust/math/mub/t1_center_gram.rs) [Center rank census](../../code/rust/math/mub/center_locus.rs) · [Dimension count](../../fm/lean/MUB/CenterLocus.lean) The minimum over states varies continuously on the connected family. Accepting either cited exhaustive classification gives the full set of floors $[E_-,E_+]\cup\{(24-\sqrt6)/120\}$. The associated quantifiers are worth retaining. A single preparation can have a match rate of 17.85% even though that rate lies outside the set of floors. [December manuscript][december] · [Verification and previous review](../product_paper_ripper/one_equator_three_axes/1_README.md)

Purity is essential. In the isolated product settings, take $I_2/2\otimes ee^*$ with $e$ a vector in the unused qutrit basis. Every one of the six outcomes then has probability $1/6$, and independent copies match with probability $1/6$. This gives a counterexample to extending the first table of floors to arbitrary mixed preparations. [Erlwein, pp. 12–14][december]

## 3. From a floor to a calibrated exclusion

Suppose $C_T(v)\ge L$ for the preparation in question. Let $q_{Bj}$ be the reported probabilities and suppose each differs from its ideal $p_{Bj}$ by at most $e$. If every reported entry lies within $r$ of $1/6$, then each ideal deviation is at most $r+e$. There are eighteen entries, so the identity in §2 gives

$$
 C_T(v)\le \tfrac16+6(r+e)^2 .
$$

This yields a test on the supplied lower bound. A strictly positive gap $L-1/6-6(r+e)^2$ forces at least one reported outcome outside the proposed tolerance. Without calibration error the largest absolute deviation is at least $\sqrt{(L-1/6)/6}$. This bound concerns one prospective fourth **ray** across the original triple. An entire orthonormal fourth basis would have to meet the same requirement for every one of its rays.

For an exact triple in the named family, take $L=6671528671451/39062500000000$, the lower end of the printed decimal enclosure for $E_-$. The isolated value is larger, so the same $L$ applies to every complex triple on the classification terms. With $e=1/1000$ and $r=1/40$, the ceiling is exactly $64021/375000$. The gap is

$$
 \frac{8023514353}{117187500000000}>0.
$$

Thus at least one of the eighteen readings differs from $1/6$ by **more than 2.5 percentage points** even when each reported probability is allowed an error of 0.1 percentage point relative to the ideal. An experiment using this result would need to establish that error budget, including sampling uncertainty if the readings are empirical. The Rust command accepts rational lower bounds and tolerances. Lean proves the rational sum-of-squares implication and the strict numerical comparison. The argument in this section supplies the real-probability version; the analytic floor remains an input. [Rust arithmetic](../../code/rust/math/mub/agreement.rs) · [Lean proof](../../fm/lean/MUB/AgreementMargin.lean)

An earlier Omega result gives robustness when the **measuring matrices themselves** vary. For the six Diţă seeds, fix the standard basis and take any vector exactly flat in it. Vary each real and imaginary part of the twelve other normalized columns by at most 1/1000. At least one squared overlap differs from 1/6 by strictly more than 1/40,000. The proof returns an index of a column of the perturbed input. It addresses a different source of error from the reported probability bound above. [Diţă theorem](../../fm/lean/Math/DitaTorus.lean) · [Source-bound receipt](../../dag/derivations/integration/dita_torus_replay/DitaTorus.json)

## 4. A character identity across the archive and the classification

Let $A$ and $B$ be three-by-three circulants with unit-modulus first rows, and put $M=\begin{pmatrix}A&B\\ B^*&-A^*\end{pmatrix}$. For a charge vector $c$ define the **unnormalized** character sum $g_M(c)=\sum_k\prod_j M_{jk}^{c_j}$. The six symbols in the first rows can be treated as independent phases. If $c$ contains three $+1$ and three $-1$ entries, each column contributes a signed Laurent monomial. The three left-column exponent vectors form precisely the same multiset as the three right-column exponent vectors. The minus sign on the lower-right block makes the two sums cancel. The same argument applies to $M^T$.

Jaswal explicitly credits the 18 October repository proof of the all-permutations statement of Proposition 9.12(b); he also identifies an earlier identity-permutation case by other authors. The surviving Omega Codex proof gives the parity argument for first rows $(1,b,c)$ and $(1,e,f)$ and both printed charges. Its Lean companion supplies explicit column pairings for the 20 masks. We use those exponent definitions to check the six-independent-phase block formula and its transpose. Rust checks all $20\times2\times2=80$ cases for both displayed charges, in both orientations. Lean checks the complete finite multiset identity for the magnitude-one charge and its preservation by integer scaling. Older native routines also evaluate squared norms, while OpenAI’s comparator defines $g$ with a factor $1/6$. All three conventions agree on vanishing. Their nonzero outputs require the indicated normalization. [Carroll’s preserved proof][carroll-proof] · [Archived Lean pairing](../../fm/lean/MUB/SzollosiLaurentPairing.lean) · [Jaswal, pp. 58–59][jaswal-credit] · [Old native evaluator][evaluator] · [New symbolic check](../../code/rust/math/mub/two_circulant.rs)

The parity calculation also gives a useful consequence. For every **odd integer** $m$, the substitution $z\mapsto z^m$ preserves the lower-right sign and scales every exponent vector by $m$. Hence $g_M(mc)=g_{M^T}(mc)=0$. For an even $m$, take all six input phases equal to one. Every character term is then $+1$, so the unnormalized sum is six. This is a counterexample on the stated unit-entry block class. The conclusion applies to the displayed block form and its transpose; carrying an odd-dilation claim through *every* clocked triplet would also require the other transition cases in Proposition 9.12. [Lean exponent matching](../../fm/lean/MUB/TwoCirculant.lean) · [Source statement and attribution][jaswal-credit]

A separate exact control concerns six row ratios that are sixth roots of unity. If both their first and second power sums vanish, the counts at exponents 0, 2 and 4 are equal, as are those at 1, 3 and 5. The two parity classes are the fibers of cubing, and each sums to zero. In increasing exponent order the three possible histograms are (2,0,2,0,2,0), (1,1,1,1,1,1) and (0,2,0,2,0,2). Three copies each of 1 and −1 show why the second moment matters. OpenAI proves a broader two-fiber statement for row ratios when both the matrix and its entrywise square are Hadamard. Our sixth-root specialization is checked by an exact Rust census of 462 histograms and by Lean. [Upstream theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/Hadamard/CubeFibers.lean#L172-L178) · [Lean](../../fm/lean/MUB/CubeFibers.lean) · [Rust](../../code/rust/math/mub/cube_fibers.rs)

One further exact control evaluates a single candidate quartet from the native campaign: the identity, the Fourier basis, its quadratic chirp, and Tao's matrix. Their order-2 frame potential is 45. Four mutually unbiased bases in dimension six would give 36, so this ensemble has defect 9 and still lies above the Welch bound $192/7$. The defect does not show that no quartet exists. A second copy of the Fourier basis in place of Tao's matrix, an altered identity entry, and a reading of the defect as a nonexistence proof are rejected. [Frame potential](../../code/rust/math/mub/frame_potential.rs) · [Lean counts](../../fm/lean/MUB/FramePotential.lean)

## 5. How the two classifications enter

Cárdenes Wuttig and Tindall reconstruct order-six Hadamards outside the Fourier and Tao exceptions from matched strict seeds, use connectedness to support the atlas, and then classify triples on a covered set. Four of the 2,775 seed rows use a minimum-transition ordering. The Fourier chart has a separate core and shell. Jaswal instead recognizes constructed triplets through a clock and proves that every triplet reaches one through a finite directed graph. Our reviews check the record partitions and selected exact identities. Each paper’s global geometric, branch and numerical arguments remain attributed to its authors. A direct proof of no four bases, by itself, would leave the floor spectrum undetermined. [Topology paper][ct] · [Clock paper][jaswal]

## 6. Remaining mathematical work

The complex classification does not apply to right-quaternionic vectors. Erlwein gives four quaternionic bases. His deposited Lean file and our Rust calculation over the twelfth cyclotomic field check their 144 within-basis Gram entries and 216 cross-basis squared norms. Repeating one axis changes a required unnormalized squared norm of 96 to 192. [Exact Rust quartet](../../code/rust/math/mub/quaternionic_quartet.rs) · [Erlwein’s Lean quartet](../../fm/lean/MUB/QuaternionicMUB6.lean)

Erlwein also proves that the largest mutually orthogonal subset of his 384 isolated rays and eight circles has size two. Two of the isolated rays cannot occur in an orthogonal triple even when the third ray is unrestricted. The generic obstruction on the circle-pair tori and the 96 checked phase pairs leave exceptional phases and unclassified rays open. On the four equal-sign components of $v=iu$, the exact interval checker extends the exclusions to the closed Cayley interval $[-1/200000,1/200000]$ using five contiguous subintervals. Each gives a cubic upper bound strictly below $1/8$ for an unrestricted candidate third ray. [Interval calculation](../../code/rust/math/mub/quaternionic_obstructions/circles.rs) A fifth basis would require six mutually orthogonal unbiased rays. [Quaternionic results][quaternion]

The Omega dimension-ten search has a different target. Its 460-digit numerical reconstruction and 77 bounded relation searches constrain candidate formulas. The stabilizer census finds an antiunitary fixer at its stated numerical tolerance, correcting the earlier trivial-stabilizer account. These observations leave the global optimum and its algebraic form unresolved. The claim ledger records the inputs needed to upgrade each conclusion. [Native replay guide][native] · [Claim ledger](paper_claim_ledger.md)

[original]: https://github.com/dbccpage/omega_codex/tree/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/0_mub_invariant_systems
[extension]: https://github.com/dbccpage/omega_codex/tree/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/1_mub_omega_extension
[december]: https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes.pdf
[archive]: https://github.com/dbccpage/omega_codex/tree/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6
[native]: ../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md
[evaluator]: ../../code/rust/sciences/physics/quantum_physics/mub/native/mub6_matolcsi_weiner_conj2.rs
[quaternion]: https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201/One_equator_three_axes_sources/quaternion-extension.tex#L185-L251
[jaswal-credit]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58
[jaswal]: https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf
[ct]: https://arxiv.org/pdf/2611.06917v1

[carroll-proof]: https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/documentation/theorem_two_circulant_parity_pairing.md
