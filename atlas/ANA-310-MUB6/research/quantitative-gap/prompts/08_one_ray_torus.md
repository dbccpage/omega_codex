# 08. Q6-ONE-RAY-TORUS

You are working on Jeremy H. Carroll's Omega Codex proof programme. Give mathematical reasoning with explicit hypotheses, inequalities and exact constants. An unverified computation, a numerical fit, a claim about an exact quartet, or model confidence does not establish the requested statement. If you do not finish, return the exact remaining lemma rather than a confident sketch.

## Target node: `Q6-ONE-RAY-TORUS` (status `OPEN`)

Prove, without importing any classification of complex Hadamard matrices of order 6, any computer-assisted coverage, or the assertion N(6) = 3:

> For every pair of 6 × 6 complex Hadamard matrices A, B (entries of modulus 1/√6 after normalization) such that (I₆, A, B) is an exact triple of mutually unbiased bases, there is **no** unit vector v ∈ ℂ⁶ with |⟨e, v⟩|² = 1/6 for every column e of I₆, A and B.

Equivalent forms that you may use:

1. **Coupled torus.** With z = √6·v, there is no z ∈ T⁶ (all |zᵢ| = 1) with |(A*z)ⱼ| = 1 and |(B*z)ⱼ| = 1 for all j.
2. **Quadratic matrix.** There is no Hermitian X ∈ M₆(ℂ) with tr X = 0, X² = 4X + 5I₆, and diag(B_r* X B_r) = 0 for r = 0, 1, 2 (B₀ = I, B₁ = A, B₂ = B). This is `IsUnbiasedQuadMatrix ![1, A, B] X`, and its equivalence with a common unbiased ray is kernel-checked in Lean as `MUB.isUnbiasedQuadMatrix_iff_common_ray` via X = 6vv* − I.

## Why this node is next

Its dependencies are closed: `Q6-REDUCE` (PROVED) and `BARRIER-C0-C1-PROJECTION` (VERIFIED). On its own it would discharge `Q6-EXACT-POSITIVITY`, which accepts any one of three routes. Lean already wires the statement above to the zero-import global gap:

- `q6ResidualPoly_pos_of_no_quad_matrix`: the 156-variable degree-8 integer residual is positive on [−1, 1]¹⁵⁶;
- `exists_gt_two_eta_of_no_quad_matrix`, `q6_global_gap_witness_of_no_quad_matrix`: GlobalGapWitness with η = 10^(−6379·9¹⁵⁶);
- `q6_select_witness_of_no_quad_matrix`: original-order index selection from rational enclosures of width ≤ η/2.

None of these takes `ExactTripleClockTerms`, which holds the imported symmetry coverage and Sun's Theorem 8.2. Your proof is the only missing premise on this route.

## Results you may use (identify each one where you use it)

- Left-unitary gauge: B_r ↦ U B_r preserves every |(B_r* B_s)ᵢⱼ|². Right column phases and column permutations also preserve all squared overlaps.
- C⁰ orthogonality (`mub_diag_orthogonality`): the 5-dimensional traceless diagonal subspaces D_r = {B_r diag(d) B_r* : Σdᵢ = 0} are pairwise trace-orthogonal for an MUB pair. Their orthogonal complement W in the 35-dimensional traceless Hermitian matrices has dimension 20.
- C¹ identities: any admissible X has ((B_r* X² B_r))ᵢᵢ = 5, so ‖X‖_F² = 30 (`diag_sq_eq_five_of_quad_matrix`). It also has spectrum {5, −1⁽⁵⁾} and 120 − tr X³ = Σ(5 − λᵢ)(λᵢ + 1)² (`cubic_trace_gap_identity`).
- Isolated and family floors already certified elsewhere: the isolated triple T₀ has wall m(T₀) = (24 − √6)/120, and the Szöllősi family has a certified floor m(T) > 1/6. You may use these only as checks, not to replace a classification.

## Arguments that are known to fail (do not repeat them)

- **Projection or moment arguments alone (C⁰/C¹).** For any rank-1 P = vv*, put X = 6P − I. Any three mutually orthogonal 5-dimensional subspaces D₀, D₁, D₂ of X^⊥ (dimension 34) satisfy every projection, orthogonality, quadratic and cubic trace identity above. An obstruction must use the commutative projector algebra of each basis (P_{r,i} P_{r,i'} = δ P_{r,i}, Σᵢ P_{r,i} = I) together with the Bargmann 3-cycle phases ⟨eᵢ, aⱼ⟩⟨aⱼ, b_k⟩⟨b_k, eᵢ⟩.
- **Dimension-blind inequalities.** Complete sets of d + 1 MUBs exist in d = 4 and d = 5. In d = 5 the torus system has 20 exact solutions. Any argument that does not use d = 6 specifically (for example, that 6 is not a prime power) is refuted by these controls. Check every step of your argument against d = 4 and d = 5 and state where it breaks there.
- **Welch / frame-potential confusion.** The k = 1 bound N²/d = 96 and the k = 2 bound 2N²/(d(d+1)) = 192/7 ≈ 27.43 are different. FP = 36 for four MUBs in d = 6 does not contradict k = 2, and the analogous values in d = 4, 5 (28 < 64, 32 < 80) show that the comparison excludes nothing.
- **C₂ row quotients on F₆ and independent row dephasing.** Dephasing B₀ and B₁ independently changes cross overlaps. Two dephased Hadamards with all-ones first columns give overlap probability 1.
- **Local box certificates without landing.** A local exclusion near a chosen triple does not give a global statement unless a landing map is proved for every exact triple.

## What a complete answer contains

1. A proof of the boxed statement, with every lemma stated and its hypotheses listed. Mark which steps are elementary, which use a named published theorem (give the exact citation and statement), and which are new.
2. For each new lemma: a falsification check you ran or that we can run. Name the exact matrices (for example the Fourier matrix F₆, the Björck circulant, the Tao matrix S₆, the Szöllősi family at a stated parameter), say what quantity is computed, and give the expected value.
3. The step where the argument uses d = 6, and the exact statement that fails for d = 4 and d = 5.
4. If you stop short: the smallest remaining lemma, stated so it can be checked or refuted on its own, and the obstruction that blocked you.

## Output discipline

- State the narrowest claim the argument supports. Do not write "proves N(6) = 3": this node excludes a common unbiased ray for an exact triple and nothing more.
- Use "terms" for the conditions a result holds on. Avoid "obviously", "clearly", "trivially" and "it is well known" unless you give the citation.
- Prefer a short algebraic or geometric argument to a sweeping search. If you propose computation, say exactly what would be certified (exact arithmetic, interval enclosures with stated widths) and what follows from it.

Omega rule throughout: identify the obstruction, remove it with the available structure, and enlarge the structure only when a witness shows why that is necessary.
