# The Product-Ceiling Law: f_prod = (d − a)/(d − 1)

Status: derived 2026-06-11 from the projector-polytope framework; verified
numerically on the measured rooms (4/5, 8/9, 12/13, 6/7) and out-of-sample
(see the verifier module). Lean/mathlib formalization is a declared target.

## Setting

Work in Herm₀(d) with Q_v = vv* − I/d, ⟨Q_v, Q_w⟩ = |⟨v,w⟩|² − 1/d, and
‖Q_v‖² = 1 − 1/d for every unit v. Let k orthonormal bases of C^d be
pairwise mutually unbiased; their centered projectors span k mutually
orthogonal (d−1)-dimensional simplex subspaces. Write P for the projection
onto the total span and R = I − P for the residual. Fourth-simplex
feasibility of a unit vector v is f(v) = ‖R Q_v‖² / ‖Q_v‖².

## Lemma 1 (the feasibility identity)

Fix one basis {w_j} and let t be the vector of inner products
t_j = ⟨Q_v, Q_{w_j}⟩ = p_j − 1/d, where p_j = |⟨v, w_j⟩|² is the outcome
distribution of v against the basis. The Gram matrix of {Q_{w_j}} is
G = I − J/d. Since the Q_{w_j} are linearly dependent (they sum to 0), the
squared projection of Q_v onto the simplex span is the Gram-pseudoinverse
form ‖P_i Q_v‖² = t†G⁺t; G is itself the orthogonal projector onto ⟨1⟩^⊥,
so G⁺ = G, and t ∈ ⟨1⟩^⊥ (Σ_j t_j = 1 − d·(1/d) = 0) gives
t†G⁺t = ‖t‖². Hence the squared projection onto simplex i is exactly
Σ_j (p_j^{(i)} − 1/d)², and with the k simplex subspaces mutually
orthogonal,

    f(v) = 1 − [ Σ_{i=1}^k Σ_j (p_j^{(i)} − 1/d)² ] / (1 − 1/d).

Feasibility is 1 minus the normalized total non-uniformity: a vector
unbiased to all k bases — e.g. any member of a hypothetical fourth MUB —
has f = 1 exactly, and conversely f = 1 forces unbiasedness to all k
bases (a vanishing sum of squares).

## Lemma 2 (the tiling/purity identity, self-contained)

For a COMPLETE MUB set of C^a (a+1 bases) the simplex spans exhaust
Herm₀(a): each span is (a−1)-dimensional (the Gram I − J/a has rank a−1),
the a+1 spans are mutually orthogonal, and (a+1)(a−1) = a² − 1 =
dim_R Herm₀(a), so the orthogonal sum is everything. For any unit α the
projection of Q_α onto Herm₀(a) is then Q_α itself, i.e.
Σ_{i=1}^{a+1} Σ_j (q_j^{(i)} − 1/a)² = 1 − 1/a. Expanding per basis,
Σ_j (q_j − 1/a)² = Q_i − 1/a with the collision probability
Q_i = Σ_j (q_j^{(i)})², so

    Σ_{i=1}^{a+1} Q_i = (1 − 1/a) + (a+1)/a = 2.

(The classical pure-state identity of Ivanovic 1981 / Wootters–Fields
1989, Σ_{i,j} p_{ij}² = Tr ρ² + 1, here a corollary of the tiling
picture.)

## Theorem (product ceiling)

Let d = a·b and let the k = a+1 known bases be ALIGNED product bases
{A_i ⊗ B_i} where {A_1, …, A_{a+1}} is a COMPLETE MUB chain of C^a and
the B_i are pairwise-MU bases of C^b. Then:

(i) INEQUALITY (no B-side hypothesis needed): for every product unit
    vector v = α ⊗ β,

        f(α ⊗ β) ≤ (d − a)/(d − 1).

(ii) EQUALITY holds iff there exists a unit β ∈ C^b unbiased to every
    used B_i — one sufficient source being any vector of a further B-side
    basis unbiased to all of them (e.g. when the B_i are taken from a
    standard complete chain of a prime b with k ≤ b) — and then the
    maximum is attained at α ⊗ β for ARBITRARY α.

### Proof

For v = α⊗β the outcome distribution against A_i ⊗ B_i factors,
p^{(i)}_{jl} = q_j^{(i)} r_l^{(i)}, and

    Σ_{jl} (q_j r_l − 1/d)² = Q_i R_i − 1/d,

using Σq = Σr = 1 (expand the square; the cross term gives −2/d and the
constant ab/d² = 1/d). By Lemma 1,

    f(α⊗β) = 1 − [ Σ_{i=1}^{k} Q_i R_i − k/d ] / (1 − 1/d),

so maximizing f means minimizing Σ Q_i R_i. Write R_i = 1/b + s_i with
s_i ≥ 0 (1/b is the collision floor). Then

    Σ Q_i R_i = (1/b) Σ Q_i + Σ Q_i s_i = 2/b + Σ Q_i s_i ≥ 2/b,

by Lemma 2 (the A-chain is complete) — this proves (i). Since every
Q_i ≥ 1/a > 0, equality forces s_i = 0 for all i — β exactly unbiased to
every used B_i — which is precisely the condition of (ii) and imposes
nothing on α. Substituting,

    Σ Q_i R_i − k/d = 2/b − (a+1)/(ab) = (2a − a − 1)/(ab) = (a − 1)/d,

    max f = 1 − (a−1)/d · d/(d−1) = 1 − (a−1)/(d−1) = (d − a)/(d − 1). ∎

### Checks

| room | a | d | predicted | measured (wall study) |
|---|---|---|---|---|
| 2×3, k=3 | 2 | 6 | 4/5 = 0.800000 | 0.800000000 |
| 2×5, k=3 | 2 | 10 | 8/9 = 0.888889 | 0.888888889 |
| 2×7, k=3 | 2 | 14 | 12/13 = 0.923077 | 0.923076923 |
| 3×5, k=4 | 3 | 15 | 6/7 = 0.857143 | 0.857142857 |
| 3×7, k=4 | 3 | 21 | 9/10 = 0.900000 | (out-of-sample target) |
| 2×11, k=3 | 2 | 22 | 20/21 = 0.952381 | (out-of-sample target) |

### Remarks

1. The ceiling depends only on (a, d) — the size of the COMPLETED factor —
   not on b's arithmetic. The completed factor is the obstruction: once one
   tensor factor's MUB chain is exhausted, no product vector can erase the
   non-uniformity forced through it (quantitatively: exactly (a−1)/(d−1) of
   the norm is pinned inside the known simplices).
2. The attainment set is a manifold (any α ⊗ any unused-basis β), which
   explains why the product-constrained ascent in the wall study reached
   the ceiling so reliably.
3. Corollary: f_prod < 1 strictly, and since the MU constraint applies
   per vector (every vector of a fourth basis must individually have
   f = 1 by Lemma 1), EVERY vector of any fourth MUB basis unbiased to a
   triple of the stated aligned product form must be entangled — entangled
   across the C^a ⊗ C^b split used in the theorem (at d = 6 the only
   nontrivial split). Mixed product triples (McNulty–Weigert type, where
   the B-factor varies with the A-index) and non-product triples are
   outside this theorem's scope. The wall study's entangled advantage
   (e.g. 0.1535 at d = 6) measures how much of the gap entanglement
   recovers but does not close.
4. If k < a+1 and the used A-bases form a sub-chain of a complete MUB
   chain of C^a (automatic for a = 2), Lemma 2 applied to the completion
   with the a+1−k dropped terms each ≤ 1 gives the one-sided
   Σ_{i≤k} Q_i ≥ 2 − (a+1−k); and when BOTH factor chains still extend, a
   product vector from unused bases on both sides reaches f = 1 —
   consistent with the open doors at k < a+1 in every measured room. For
   pairwise-MU A-bases that do NOT extend to a complete chain
   (unextendable sets exist, e.g. in d = 4), the bound is not derived
   here.
