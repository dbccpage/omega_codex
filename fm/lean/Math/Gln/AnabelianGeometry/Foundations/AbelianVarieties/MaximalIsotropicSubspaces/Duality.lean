import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.LimitMatrix

noncomputable section

open Classical Matrix

namespace PadicSections.G.ZarhinThetaJacobians

theorem dotProduct_mulVec_antisymm_of_transpose_eq_neg {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (Ψ : Matrix n n ℤ_[l])
    (hanti : Ψᵀ = -Ψ) (u y : n → ℚ_[l]) : u ⬝ᵥ Ψq Ψ *ᵥ y = -(y ⬝ᵥ Ψq Ψ *ᵥ u) := by
  have hT : (Ψq Ψ)ᵀ = -Ψq Ψ := by
    ext i j
    have h := congrFun (congrFun hanti i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Ψq, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply, h, PadicInt.coe_neg]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

theorem exists_mem_norm_sub_le_one_of_dual_integral {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (Ψ : Matrix n n ℤ_[l])
    (hΨ : IsUnit Ψ.det) (hanti : Ψᵀ = -Ψ) (W : Submodule ℚ_[l] (n → ℚ_[l]))
    (hW : ∀ y, y ∈ W ↔ ∀ x ∈ W, x ⬝ᵥ Ψq Ψ *ᵥ y = 0) (x : n → ℚ_[l])
    (hx : ∀ w ∈ W, (∀ i, ‖w i‖ ≤ 1) → ‖x ⬝ᵥ Ψq Ψ *ᵥ w‖ ≤ 1) :
    ∃ w ∈ W, ∀ i, ‖(x - w) i‖ ≤ 1 := by
  let ι₀ : (n → ℤ_[l]) →ₗ[ℤ_[l]] (n → ℚ_[l]) := (Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft n
  have hι₀ : ∀ v i, ι₀ v i = ((v i : ℤ_[l]) : ℚ_[l]) := fun v i => rfl
  let L : Submodule ℤ_[l] (n → ℤ_[l]) := (W.restrictScalars ℤ_[l]).comap ι₀
  have hL : ∀ v, v ∈ L ↔ ι₀ v ∈ W := fun v => Iff.rfl
  have hsm : ∀ (r : ℤ_[l]) (y : n → ℚ_[l]), r • y = ((r : ℚ_[l])) • y := by
    intro r y; rw [← PadicInt.algebraMap_apply, algebraMap_smul]
  have hsc : ∀ (r : ℤ_[l]) (q : ℚ_[l]), r • q = (r : ℚ_[l]) * q := fun r q => by
    rw [Algebra.smul_def, PadicInt.algebraMap_apply]
  have : Module.IsTorsionFree ℤ_[l] ((n → ℤ_[l]) ⧸ L) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r q hq => ?_
    induction q using Submodule.Quotient.induction_on with
    | H v =>
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero, hL]
    rw [hL, map_smul, hsm] at hq
    have hr' : ((r : ℚ_[l])) ≠ 0 := by
      intro h; exact hr (PadicInt.ext (by simpa using h))
    have := W.smul_mem ((r : ℚ_[l]))⁻¹ hq
    rwa [smul_smul, inv_mul_cancel₀ hr', one_smul] at this
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  have hs' : ∀ q, L.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  let P : (n → ℤ_[l]) →ₗ[ℤ_[l]] (n → ℤ_[l]) := LinearMap.id - s ∘ₗ L.mkQ
  have hP : ∀ v, P v ∈ L := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    change L.mkQ (v - s (L.mkQ v)) = 0
    rw [map_sub, hs', sub_self]
  have hPL : ∀ v ∈ L, P v = v := by
    intro v hv
    change v - s (L.mkQ v) = v
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hv, map_zero, sub_zero]
  let T : (n → ℤ_[l]) →ₗ[ℤ_[l]] ℚ_[l] :=
    { toFun := fun v => x ⬝ᵥ Ψq Ψ *ᵥ ι₀ (P v)
      map_add' := by intro a b; simp only [map_add, Matrix.mulVec_add, dotProduct_add]
      map_smul' := by
        intro r a
        simp only [map_smul, hsm, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply]
        rw [smul_eq_mul, hsc] }
  have hT : ∀ v, T v = x ⬝ᵥ Ψq Ψ *ᵥ ι₀ (P v) := fun v => rfl
  have hint : ∀ v : n → ℤ_[l], ∀ i, ‖ι₀ v i‖ ≤ 1 := fun v i => by
    rw [hι₀]; exact PadicInt.norm_le_one _
  let c : n → ℤ_[l] := fun j =>
    ⟨T (fun i => if j = i then 1 else 0), by rw [hT]; exact hx _ (hP _) (hint _)⟩
  have hc : ∀ j, ((c j : ℤ_[l]) : ℚ_[l]) = T (fun i => if j = i then 1 else 0) := fun j => rfl
  let z : n → ℤ_[l] := (Ψᵀ)⁻¹ *ᵥ c
  have hz : ∀ y : n → ℤ_[l], ι₀ z ⬝ᵥ Ψq Ψ *ᵥ ι₀ y = ((c ⬝ᵥ y : ℤ_[l]) : ℚ_[l]) := by
    intro y
    have e1 : z ⬝ᵥ Ψ *ᵥ y = c ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]), Matrix.one_mulVec]
    rw [← e1]
    have e2 : ((z ⬝ᵥ Ψ *ᵥ y : ℤ_[l]) : ℚ_[l]) =
        (PadicInt.Coe.ringHom : ℤ_[l] →+* ℚ_[l]) (z ⬝ᵥ Ψ *ᵥ y) := rfl
    rw [e2, RingHom.map_dotProduct]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [RingHom.map_mulVec]
    rfl
  have hperp : ∀ v ∈ L, (x - ι₀ z) ⬝ᵥ Ψq Ψ *ᵥ ι₀ v = 0 := by
    intro v hv
    rw [sub_dotProduct, hz, sub_eq_zero]
    have h1 : x ⬝ᵥ Ψq Ψ *ᵥ ι₀ v = T v := by rw [hT, hPL v hv]
    rw [h1, LinearMap.pi_apply_eq_sum_univ T v]
    have h2 : ((c ⬝ᵥ v : ℤ_[l]) : ℚ_[l]) = ∑ i, ((v i : ℤ_[l]) : ℚ_[l]) * (c i : ℚ_[l]) := by
      rw [dotProduct, PadicInt.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PadicInt.coe_mul, mul_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsc, hc]
  have hperpW : ∀ w ∈ W, (x - ι₀ z) ⬝ᵥ Ψq Ψ *ᵥ w = 0 := by
    intro w hw
    obtain ⟨N, hN⟩ := exists_norm_prime_pow_smul_le_one w
    let v : n → ℤ_[l] := fun i => ⟨((l : ℚ_[l]) ^ N • w) i, hN i⟩
    have hv : ι₀ v = (l : ℚ_[l]) ^ N • w := funext fun i => rfl
    have hvL : v ∈ L := by rw [hL, hv]; exact W.smul_mem _ hw
    have := hperp v hvL
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl0)
  refine ⟨x - ι₀ z, ?_, ?_⟩
  · rw [hW]
    intro u hu
    rw [dotProduct_mulVec_antisymm_of_transpose_eq_neg Ψ hanti, hperpW u hu, neg_zero]
  · intro i
    rw [sub_sub_cancel]
    exact hint z i

end PadicSections.G.ZarhinThetaJacobians
