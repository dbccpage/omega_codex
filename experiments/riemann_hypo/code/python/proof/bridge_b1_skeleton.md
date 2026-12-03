# Bridge B1 skeleton — finite W_N to continuum Weil positivity

**AuthorityEffect:** None  
**Cycle:** 027, corrected in the PR #204 review
**Status:** CONDITIONAL / OPEN; no RH claim.

**Withdrawal.** The previous single theorem listed real-even factorization,
full-slice spline density, and H^s explicit-formula admissibility as verified
classical imports. The first two are false as stated; the third was not
established. The conditional statement below retains the valid support and
continuity arguments without those premises. Historical Path-B replays are
`NOT_CERTIFIED`, not proofs of any universal positivity premise.

## 0. Controlling classes and functional

For L>0 let V_L be the real even C² functions on R supported in [-L,L],
with norm ||F||_C² = ||F||∞ + ||F'||∞ + ||F''||∞. Let
\[
 \mathcal A_{\rm comp}=\{F\in C_c^2(\mathbb R):F\text{ real and even},
         \ \varphi_F(t)\ge0\ \forall t\in\mathbb R\},
 \qquad
 \mathcal A_N^{\rm slice}=\mathcal A_{\rm comp}\cap V_{\log N}.
\]
The arithmetic-plus-archimedean functional T and finite-prime functional W_N
use the convention in `archimedean_w_infty.md`. Compact support gives
W_N(F)=T(F) on this slice: every omitted prime-power evaluation is zero.

The separate real-even-square class is
\[
 \mathcal A_N^\square=\{g*g:g\in C_c^2(\mathbb R)\text{ real and even},
               \operatorname{supp}g\subset[-\log N/2,\log N/2]\}.
\]
It is contained in, but is not equal to, the full slice. Nor is it dense
there in fixed-support C² or in the claimed H^s window: see the constructive
counterexample in `a_n_controlling_definition.md` §§9–10.

## 1. Repaired conditional theorem (RH-BRIDGE-THEOREM / BDG-02)

**If** W_N(F)≥0 for every integer N≥2 and every F in A_N^slice,
**then** RH holds. Conversely RH implies this full-slice positivity.

*Reason.* Each compact support is covered by some log N. The finite-prime
expression then equals T exactly. The compact-support criterion and the
explicit reduction from arbitrary smooth autocorrelations to the full
real-even positive-type slice are written in `weil_criterion_finite_wn.md`
§3.1. The C_c² explicit-formula hypotheses and Fourier normalization are
checked in `archimedean_w_infty.md` §2.1. These are analytic imports and
arguments, not formal Lean proofs. The positivity premise is unproved.

This theorem uses **full-slice** positivity, not positivity of an arbitrary
finite matrix, not positivity only on real-even squares, and not an
infimum computed from raw Gram eigenvalues.

## 2. Finite model and normalization

For a declared real even generator basis ψ_k with half-support, define
\[
 g_b=\sum_k b_k\psi_k,\qquad F_b=g_b*g_b,\qquad
 \mathcal S_{N,M}=\{F_b:b\in\mathbb R^{d(N,M)}\}.
\]
The generator span is linear; its square image S_N,M is **not** generally
a vector subspace of functions F. The matrix identity is
\[
 W_N(F_b)=b^\top G_{N,M}b,\qquad
 (G_{N,M})_{jk}=W_N(\psi_j*\psi_k).
\]
A minimum under ||g_b||₂=1 uses B_jk=〈ψ_j,ψ_k〉 and the quotient
bᵀGb/(bᵀBb). No orthonormality of the implemented basis is assumed.

Cycles 19–26 and origin-mode follow-ups recorded finite floating replays
under declared quadrature bounds, not validated all-N/all-M positivity.
The basis families must also remain distinct: margin-only, origin+margin,
and the true even-cardinal family do not have the same origin jets or
refinement properties. `sl02_origin_density.md` states the exact distinction.

## 3. Continuity and support exhaustion that remain valid

### B1c / SL-01: fixed support

The explicit C² estimate is
\[
 |T(F)|\le C(L)\|F\|_{C^2},\qquad
 C(L)=8\sinh(L/2)+2S(L)+(2L/\pi)(4\log3-2\log2+12).
\]
It follows from the analytic estimates in `t_continuity_modulus.md` §§0–6,
including its global digamma series bound. This is independent of RH.
That note also gives a corrected H^s continuity estimate for each fixed
support and s>1/2, for the arithmetic-plus-archimedean functional. It does
not equate the whole H^s carrier with the C_c² admissible class.

### B2a / B3b: compact support exhaustion

If supp F⊂[-L,L], then F lies in A_N^slice for N≥e^L. Taking F_N=F from
that point on gives W_N(F_N)=T(F) identically. No density theorem, cutoff,
or interchange of an infinite prime sum is needed for this constant tail
of the sequence.

If a different argument uses errors on growing supports [-L_j,L_j],
uniform C² bounds alone do not suffice: the estimate requires
C(L_j)||F_j−F||_C²→0. This is distinct from the constant-sequence argument.

## 4. The finite-to-full-slice gap

For any fixed N the following **conditional schema** is valid: if a subset
D_N is dense in A_N^slice in a topology in which W_N is continuous, and
W_N≥0 throughout D_N, then W_N≥0 throughout the slice. Choose approximants
and pass the scalar inequality to the limit.

The advertised choice D_N=union_M S_N,M of real-even-generator squares
cannot satisfy the claimed fixed-support density premise. No amount of
finite-dimensional positivity checks repairs this false premise.
A new model, a different transfer argument, or an expanding-support
construction would need an explicit theorem with its own assumptions.
The counterexample is a barrier to this **specific transfer**, not a
proof that every possible approach in the programme must fail.

## 5. Obligation inventory (supported scope, not receipt-derived proof)

| Step | Current mathematical scope |
|------|----------------------------|
| B1a | All N and all dimensions: OPEN; sparse replays are not universal positivity |
| B1b / CP-04c | Implemented-family density needs its own proof; whole-space derivative unboundedness is not that proof |
| B1c / CP-04a | Corrected analytic fixed-support continuity estimate available; no positivity conclusion |
| B2a, B3b | Exact support exhaustion and zero arithmetic tail, from definitions |
| B3a | Growing-support error transfer requires quantified decay against C(L); uniform bounds are insufficient |
| CP-04b | Weighted Fourier L⁴ identity and product estimate available; no Besov identification |
| CP-05 | Compact-support full-slice criterion, with verified primary import and explicit class reduction |
| CP-06 | Real-even factorization / fixed-support square-to-slice density REFUTED; general autocorrelation is a different claim |
| CP-07 | C_c² sufficient-class import checked; blanket H^s absolute zero-sum claim OPEN |
| CP-09 / I_N | Normalized extremal value OPEN; zero-cancellation tail uniformity not supplied |
| RH / campaign terminal verdict | OPEN; none of the local results is a terminal outcome for all routes |

The Lean modules `ElementaryTier.lean` and `SobolevEmbeddingCutoff.lean`
prove natural-number or assumed-predicate facts. They do not define the
analytic spaces, transforms, matrices, or quadrature remainders above.

## 6. Remaining constructive work

A continuation must first choose an exact generator/test class and norm,
prove the necessary density or replacement transfer, and supply an
all-dimension positivity argument with every error bound proved. A full
negative admissible test would instead be an RH falsification candidate;
it does not require a continuum limit, but it does require a proved sign
of the full functional. Neither outcome has been supplied here.

## 7. References

- `weil_criterion_finite_wn.md` §3: compact-support criterion and class reduction.
- `archimedean_w_infty.md` §2.1: primary explicit-formula source and admissibility.
- `t_continuity_modulus.md`: analytic continuity and exact norm convention.
- `a_n_controlling_definition.md`: real-even-square counterexample and non-density.
- `sl02_origin_density.md`: distinct generator families and their actual obstructions.
- `b1a_forall_m_obstruction.md`: infimum, tail-uniformity, and mass-matrix obligations.
