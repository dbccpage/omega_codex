import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.Convex

open Filter Topology

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule
open Fintype (card)
open scoped NNReal Kronecker

noncomputable section

namespace ExactProducts

variable {O ε n κ ρ' κ' : Type} [CommRing O] [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ']
  [Fintype κ'] {f : LabelledMatrixFun O (PartitionProfile × ℝ)} {k : Matrix ε κ O}
  {out : Matrix n κ O}

theorem exists_tendsto_slope (hf : IsConvexDegree f) {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective)
    (q : κ' → PartitionProfile × ℝ) :
    ∃ L : ℝ, Tendsto (fun T : ℝ≥0 => T * f N (T⁻¹ • q)) atTop (𝓝 L) := by
  let φ (T : ℝ≥0) : ℝ := T * f N (T⁻¹ • q)
  have anti {T T' : ℝ≥0} (pos : 0 < T) (le : T ≤ T') : φ T' ≤ φ T := by
    have pos' : 0 < T' := pos.trans_le le
    have h := mul_le_apply_smul hf hN ((one_le_div₀ pos).2 le) (T'⁻¹ • q)
    have eq : T' / T * T'⁻¹ = T⁻¹ := by field_simp
    rw [smul_smul, eq, NNReal.coe_div, div_mul_eq_mul_div, div_le_iff₀' (mod_cast pos)] at h
    exact h
  have bdd {T : ℝ≥0} (pos : 0 < T) : -∑ i, (pairDegree f (q i) 0 + |(q i).2|) ≤ φ T := by
    have h := (abs_le.1 (abs_le_sum_pairDegree hf hN (T⁻¹ • q))).1
    have eq : ∑ i, (pairDegree f ((T⁻¹ • q) i) 0 + |((T⁻¹ • q) i).2|) =
        (∑ i, (pairDegree f (q i) 0 + |(q i).2|)) / T := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, pairDegree_smul hf, Prod.smul_snd, NNReal.smul_def, smul_eq_mul, abs_mul,
        NNReal.abs_eq, NNReal.coe_inv]
      ring
    rw [eq, ← neg_div, div_le_iff₀' (mod_cast pos)] at h
    exact h
  have pos (T : ℝ≥0) : 0 < max T 1 := lt_max_of_lt_right one_pos
  have lim := tendsto_atTop_ciInf (f := fun T : ℝ≥0 => φ (max T 1))
    (fun T T' le => anti (pos T) (max_le_max_right 1 le)) ⟨_, Set.forall_mem_range.2 fun T => bdd (pos T)⟩
  exact ⟨_, lim.congr' ((eventually_ge_atTop 1).mono fun T hT => by simp only [max_eq_left hT, φ])⟩

theorem slope_homogeneous (hf : IsConvexDegree f) {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective)
    {l : Filter ℝ≥0} [l.NeBot] (hl : l ≤ atTop) {G : (κ' → PartitionProfile × ℝ) → ℝ}
    (hG : ∀ q, Tendsto (fun T : ℝ≥0 => T * f N (T⁻¹ • q)) l (𝓝 (G q))) {c : ℝ≥0} (hc : 0 < c) (q) :
    G (c • q) = c * G q := by
  obtain ⟨L, hL⟩ := exists_tendsto_slope hf hN q
  obtain rfl : G q = L := tendsto_nhds_unique (hG q) (hL.mono_left hl)
  have div : Tendsto (fun T : ℝ≥0 => T / c) atTop atTop := tendsto_id.atTop_div_const hc
  refine tendsto_nhds_unique (hG (c • q))
    ((((hL.comp div).const_mul (c : ℝ)).mono_left hl).congr fun T => ?_)
  have ne : (c : ℝ) ≠ 0 := mod_cast hc.ne'
  simp only [Function.comp, smul_smul, inv_div, div_eq_inv_mul c T, NNReal.coe_div]
  field_simp

theorem twistDegree_smul
    (hom : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
      ∀ c > (0 : ℝ≥0), ∀ p, f v (c • p) = c * f v p)
    (h : (fromRows k out).mulVec.Surjective) {N : Matrix ρ' κ' O} (hN : N.mulVec.Surjective)
    {c : ℝ≥0} (hc : 0 < c) (p q) :
    twistDegree f k out (c • p) N (c • q) = c * twistDegree f k out p N q := by
  have eq : joinLabels (c • p) (c • q) = c • joinLabels p q :=
    funext fun i => (smul_labelJoin ..).symm
  simp only [twistDegree, eq, hom (surjective_twistRows h hN) c hc, hom h c hc,
    hom (surjective_of_fromRows_left h) c hc, Pi.smul_apply, Prod.smul_snd, NNReal.smul_def,
    smul_eq_mul, ← Finset.mul_sum]
  ring

theorem homogeneous_of_tendsto_twistDegree [Nonempty n] (hf : IsConvexDegree f)
    (tail : ∀ g a, pairDegree f (frame g a) 0 ≤ laplace a)
    (hom : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
      ∀ c > (0 : ℝ≥0), ∀ p, f v (c • p) = c * f v p)
    (h : (fromRows k out).mulVec.Surjective) (p : κ → PartitionProfile × ℝ) {N : Matrix ρ' κ' O}
    (hN : N.mulVec.Surjective) {l : Filter ℝ≥0} [l.NeBot] (hl : l ≤ atTop)
    {G : (κ' → PartitionProfile × ℝ) → ℝ}
    (hG : ∀ q, Tendsto (fun T : ℝ≥0 => twistDegree f k out (T • p) N q) l (𝓝 (G q))) {c : ℝ≥0}
    (hc : 0 < c) (q) : G (c • q) = c * G q := by
  refine slope_homogeneous (isConvexDegree_twistDegree hf tail h p) hN hl
    (fun q => (hG q).congr' (hl ((eventually_gt_atTop 0).mono fun T hT => ?_))) hc q
  simp only [← twistDegree_smul hom h hN hT, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

end ExactProducts
