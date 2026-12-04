# The Unaligned Product Ceiling: conditioning does not move (d − a)/(d − 1)

Status: PROVEN 2026-06-12 (general lemma + exact T1 attainment), machine-
checked in exact arithmetic over Q(i, √2, √3) by
`mub6_unaligned_product_ceiling.py` (evidence:
`evidence/unaligned-product-ceiling-2026-06-12.json`).
This note extends PRODUCT_CEILING_LAW.md, whose theorem required ALIGNED
direct product bases; round 6 observed (t1-wall-study) that the indirect
triple T1 empirically obeys the same 4/5 ceiling, "lemma extension begging."
Here is the lemma.

## Setting

As in PRODUCT_CEILING_LAW.md: f(v) = 1 − Σ_i Σ_j (p_j^{(i)} − 1/d)²/(1 − 1/d)
(Lemma 1 there), and Σ_{i=1}^{a+1} Q_i = 2 for a complete MUB chain of C^a
(Lemma 2 there, Ivanovic / Wootters–Fields).  d = a·b throughout.

Call a basis of C^d = C^a ⊗ C^b a CONDITIONED product basis when it has the
form

    M = { a_j ⊗ b  :  j = 1..a,  b ∈ B_j },

with {a_j} an orthonormal basis A of C^a and each B_j an orthonormal basis of
C^b that may depend on the A-outcome j.  Direct product bases are the
j-independent case; McNulty–Weigert's "indirect product bases" (e.g. T1's
third basis |0_y⟩⊗H_y ∪ |1_y⟩⊗H_w) are the genuinely conditioned ones.

## Theorem (conditioned-product ceiling)

Let M_1, …, M_{a+1} be pairwise mutually unbiased conditioned product bases
of C^d whose A-side bases {A_1, …, A_{a+1}} form a COMPLETE MUB chain of
C^a.  Then for every product unit vector v = α ⊗ β:

(i) f(α ⊗ β) ≤ (d − a)/(d − 1);

(ii) equality holds iff β is unbiased to every conditional basis B_{i,j}
     whose conditioning outcome α touches (⟨a_j^{(i)}, α⟩ ≠ 0).

### Proof

Write q_j^{(i)} = |⟨a_j^{(i)}, α⟩|², r_l^{(i,j)} = |⟨b_l^{(i,j)}, β⟩|²,
R_{ij} = Σ_l (r_l^{(i,j)})² ≥ 1/b, Q_i = Σ_j (q_j^{(i)})².  Against M_i the
outcome distribution is p_{jl} = q_j r_l^{(j)}, so per branch (i,j), using
Σ_l r_l = 1:

    Σ_l (q_j r_l − 1/d)² = q_j² R_{ij} − 2q_j/d + b/d².

Summing over j (Σ_j q_j = 1, ab/d² = 1/d) and over i:

    S(α⊗β) = Σ_{i,j} q_j^{(i)2} R_{ij} − (a+1)/d
           ≥ (1/b) Σ_i Q_i − (a+1)/d          [collision floor R_{ij} ≥ 1/b]
           = 2/b − (a+1)/(ab)                 [Lemma 2 on the complete A-chain]
           = (a − 1)/d,

and f = 1 − S/(1 − 1/d) ≤ 1 − (a−1)/(d−1) = (d − a)/(d − 1).  Each slack
term q_j^{(i)2}(R_{ij} − 1/b) is individually ≥ 0, giving (ii).  ∎

The aligned theorem is the special case B_{i,j} ≡ B_i.  The mechanism: an
indirect basis SPENDS one A-chain basis as conditioning, splitting its
non-uniformity as Σ_j q_j² R_{ij}; but the coefficients q_j² recombine into
Q_i, so the complete-chain tiling Σ Q_i = 2 closes the bound regardless of
which qutrit bases ride on which branch.  Alignment was never needed — only
A-side completeness.

## Corollary (T1: exact ceiling 4/5, finite attainment)

T1 = {Z₂⊗J_z; X₂⊗J_x; |0_y⟩⊗H_y ∪ |1_y⟩⊗H_w} (McNulty–Weigert Eq. 40) has
A-chain {z, x, y} — complete for a = 2 — so f_prod(T1) ≤ 4/5.  Moreover the
four qutrit bases {J_z, J_x, H_y, H_w} form a complete MUB chain of C³ (the
H_y–H_w pair is unbiased — verified exactly; the other five pairs are forced
by T1's own MU relations).  Equality requires β unbiased to J_z, J_x and to
H_y if s = |⟨0_y, α⟩|² > 0, H_w if s < 1.  Unbiasedness to all four is
impossible (Σ Q = 2 ≠ 4/3), so s ∈ {0, 1}; for s = 1, Q(J_z) = Q(J_x) =
Q(H_y) = 1/3 forces Q(H_w) = 2 − 1 = 1, a point mass.  The attainment set is
therefore EXACTLY six rays:

    |0_y⟩ ⊗ (H_w column m)   and   |1_y⟩ ⊗ (H_y column m),   m = 0, 1, 2,

each verified to give S = 1/6 and f = 4/5 in exact arithmetic.  The
conditioning pole picks the OPPOSITE Hadamard: the y-outcome that α occupies
silences one conditional basis, and the complete-chain identity pins β to a
basis vector of the remaining untouched one.

## Remarks

1. Contrast of attainment geometry: T0 (aligned) attains 4/5 on a manifold
   (arbitrary α ⊗ unbiased β); T1 attains it on 6 isolated rays.  This is
   why round 6's product-constrained ascent on T1 plateaued rarely (18/256)
   and stalled at 0.7999999998645 — a sampling artifact, now closed by exact
   attainment.
2. Since T0 and T1 are, up to equivalence, the ONLY mutually unbiased
   product triples of C^6 (McNulty–Weigert, arXiv:1111.3632), and both now
   have product ceiling exactly 4/5: every vector of a hypothetical fourth
   MUB joined to ANY product triple of C^6 must be entangled across
   C² ⊗ C³, with feasibility deficit ≥ 1/5 for product candidates.  (The
   equivalence transformations are local; ceilings are local-unitary
   invariants.)
3. The k < a+1 sub-chain case and non-complete A-side chains remain outside
   the statement, exactly as in PRODUCT_CEILING_LAW.md Remark 4.
4. Sibling result, same round: the d=12 → d=24 lift law
   11(1 − W₁₂) = 23(1 − W₂₄) found its mechanism — a stabilizer-code
   compression by the unique admissible Pauli g = X⊗Y⊗Z, proving
   23(1 − W₂₄) ≤ 11(1 − W₁₂) between true suprema (equality conjectured,
   supported at 1e-50).  See `mub6_lift_law_lemma.py` and
   `evidence/lift-law-lemma-2026-06-12.json`.
