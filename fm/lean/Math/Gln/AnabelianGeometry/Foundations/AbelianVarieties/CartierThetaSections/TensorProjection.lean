import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.RationalSpanReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_proj_smul_tmul_eq_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    {F₁ F₂ : Type} [AddCommGroup F₁] [Module Ω F₁] [AddCommGroup F₂] [Module Ω F₂]
    (S₁ : Set F₁) (S₂ : Set F₂) (π : Ω →ₗ[L] L) (hπ : π 1 = 1)
    (hLD₁ : ∀ (ι : Type) [Fintype ι] (a : ι → Ω) (x : ι → F₁), (∀ i, x i ∈ S₁) →
      ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (hLD₂ : ∀ (ι : Type) [Fintype ι] (a : ι → Ω) (x : ι → F₂), (∀ i, x i ∈ S₂) →
      ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    {ι : Type} [Fintype ι] (a : ι → Ω) (x : ι → F₁) (x' : ι → F₂) (hx : ∀ i, x i ∈ S₁)
    (hx' : ∀ i, x' i ∈ S₂) (h0 : ∑ i, a i • (x i ⊗ₜ[Ω] x' i) = 0) :
    ∑ i, ((π (a i) : L) : Ω) • (x i ⊗ₜ[Ω] x' i) = 0 := by
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent Ω (Set.range x')
  set W : Submodule Ω F₂ := Submodule.span Ω (Set.range ((↑) : b → F₂)) with hW
  have hWb : W = Submodule.span Ω b := by rw [hW, Subtype.range_coe]
  have hxW : ∀ i, x' i ∈ W := fun i => by
    rw [hWb, hbspan]; exact Submodule.subset_span ⟨i, rfl⟩
  set β : Module.Basis b Ω W := Module.Basis.span hli with hβ
  set X : ι → W := fun i => ⟨x' i, hxW i⟩ with hX
  have hbS : ∀ w ∈ b, w ∈ S₂ := by
    intro w hw; obtain ⟨i, rfl⟩ := hbs hw; exact hx' i
  have hcoef : ∀ i (w : b), ∃ l : L, β.repr (X i) w = (l : Ω) := by
    intro i w
    have hm : x' i ∈ Submodule.span Ω b := by rw [hbspan]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hm
    have hrel := hLD₂ (Option (Fin n)) (fun o => o.elim (-1) f)
      (fun o => o.elim (x' i) (fun k => (g k : F₂)))
      (fun o => by cases o with
        | none => exact hx' i
        | some k => exact hbS _ (g k).2)
      (by rw [Fintype.sum_option]; simp only [Option.elim]; rw [hfg]; simp)
    rw [Fintype.sum_option] at hrel
    simp only [Option.elim] at hrel
    have hm1 : ((π (-1) : L) : Ω) = -1 := by
      rw [show (-1 : Ω) = (-1 : L) • (1 : Ω) by simp, map_smul, hπ]; simp
    rw [hm1, neg_one_smul, neg_add_eq_zero] at hrel
    have hXi : X i = ∑ k, ((π (f k) : L) : Ω) • β ⟨g k, (g k).2⟩ := by
      apply Subtype.ext
      simp only [hX, Submodule.coe_sum, Submodule.coe_smul]
      refine hrel.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [hβ, Module.Basis.coe_span_apply]
    refine ⟨∑ k, π (f k) * (if (⟨g k, (g k).2⟩ : b) = w then 1 else 0), ?_⟩
    rw [hXi, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  choose r hr using hcoef
  have hinj : Function.Injective (W.subtype.lTensor F₁) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ W.injective_subtype
  have hE : ∀ (c : ι → Ω) (w : b), TensorProduct.equivFinsuppOfBasisRight β
      (∑ i, c i • (x i ⊗ₜ[Ω] X i)) w = ∑ i, (c i * (r i w : Ω)) • x i := by
    intro c w
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, hr,
      smul_smul]
  have hlift : ∀ c : ι → Ω, (W.subtype.lTensor F₁) (∑ i, c i • (x i ⊗ₜ[Ω] X i)) =
      ∑ i, c i • (x i ⊗ₜ[Ω] x' i) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.lTensor_tmul]
    rfl
  have h0' : ∑ i, a i • (x i ⊗ₜ[Ω] X i) = 0 := hinj (by rw [hlift, h0, map_zero])
  have hw : ∀ w : b, ∑ i, (((π (a i) : L) : Ω) * (r i w : Ω)) • x i = 0 := by
    intro w
    have e0 := hE a w
    rw [h0', map_zero, Finsupp.coe_zero, Pi.zero_apply] at e0
    have hl := hLD₁ ι (fun i => a i * (r i w : Ω)) x hx e0.symm
    rw [← hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : a i * (r i w : Ω) = (r i w) • a i := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, map_smul, smul_eq_mul, IntermediateField.coe_mul, mul_comm]
  have hZ : ∑ i, ((π (a i) : L) : Ω) • (x i ⊗ₜ[Ω] X i) = 0 := by
    apply (TensorProduct.equivFinsuppOfBasisRight β).injective
    rw [map_zero]
    ext w
    rw [hE, Finsupp.coe_zero, Pi.zero_apply]
    exact hw w
  rw [← hlift, hZ, map_zero]

theorem sum_projection_smul_eq_zero₂ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) (ι : Type) [Fintype ι]
    (a : ι → Ω) (x : ι → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (h0 : ∑ i, a i • x i = 0) :
    ∑ i, ((π (a i) : L) : Ω) • x i = 0 := by
  set e := Fintype.equivFin ι
  have h1 := placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π (Fintype.card ι) (fun j => a (e.symm j))
    (fun j => x (e.symm j)) (fun j => hx _) (by rw [← h0]; exact e.symm.sum_comp (fun i => a i • x i))
  rw [← h1]
  exact (e.symm.sum_comp (fun i => ((π (a i) : L) : Ω) • x i)).symm

theorem exists_sum_tmul_of_mem_rationalTensorSubgroup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C₁ C₂ : Cv K Ω)
    (L : IntermediateField K Ω) {t : TensorFunctionField C₁ C₂} (ht : t ∈ RationalTensorSubgroup C₁ C₂ L) :
    ∃ (n : ℕ) (x : Fin n → C₁.F) (x' : Fin n → C₂.F), (∀ i, x i ∈ C₁.FunctionSubfieldOver L ∧ x' i ∈ C₂.FunctionSubfieldOver L) ∧
      t = ∑ i, x i ⊗ₜ[Ω] x' i := by
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨f, hf, f', hf', rfl⟩ := ht
    exact ⟨1, fun _ => f, fun _ => f', fun _ => ⟨hf, hf'⟩, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | add t t' _ _ h1 h2 =>
    obtain ⟨n, x, y, hxy, rfl⟩ := h1
    obtain ⟨m, x', y', hxy', rfl⟩ := h2
    refine ⟨n + m, Fin.append x x', Fin.append y y', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hxy j
      · simpa using hxy' j
    · rw [Fin.sum_univ_add]; simp
  | neg t _ h1 =>
    obtain ⟨n, x, y, hxy, rfl⟩ := h1
    refine ⟨n, fun i => -x i, y, fun i => ⟨neg_mem (hxy i).1, (hxy i).2⟩, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.neg_tmul]

theorem coeffProjectionRationalPart_holds : CoeffProjectionRationalPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C₁ C₂ hC₁ hC₂ L hL r e u t ht hu htu
  obtain ⟨π₀, hπ₀⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  set π : Ω →ₗ[L] L := (π₀ 1)⁻¹ • π₀ with hπdef
  have hπ1 : π 1 = 1 := by
    rw [hπdef, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hπ₀]
  obtain ⟨n₀, x₀, y₀, hxy₀, rfl⟩ := exists_sum_tmul_of_mem_rationalTensorSubgroup C₁ C₂ L ht
  choose n x y hxy hu' using fun j => exists_sum_tmul_of_mem_rationalTensorSubgroup C₁ C₂ L (hu j)
  let ι := Fin n₀ ⊕ (Σ j : Fin r, Fin (n j))
  let c : ι → Ω := Sum.elim (fun _ => -1) (fun jk => e jk.1)
  let X : ι → C₁.F := Sum.elim x₀ (fun jk => x jk.1 jk.2)
  let Y : ι → C₂.F := Sum.elim y₀ (fun jk => y jk.1 jk.2)
  have hsplit : ∀ g : ι → Ω, ∑ i, g i • (X i ⊗ₜ[Ω] Y i) =
      ∑ k, g (Sum.inl k) • (x₀ k ⊗ₜ[Ω] y₀ k) +
        ∑ j, ∑ k, g (Sum.inr ⟨j, k⟩) • (x j k ⊗ₜ[Ω] y j k) := by
    intro g
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    rfl
  have h0 : ∑ i, c i • (X i ⊗ₜ[Ω] Y i) = 0 := by
    rw [hsplit]
    simp only [c, Sum.elim_inl, Sum.elim_inr, neg_one_smul, Finset.sum_neg_distrib]
    rw [htu]
    simp only [hu', Finset.smul_sum]
    abel
  have h1 := sum_proj_smul_tmul_eq_zero L (C₁.FunctionSubfieldOver L : Set C₁.F) (C₂.FunctionSubfieldOver L : Set C₂.F) π hπ1
    (sum_projection_smul_eq_zero₂ p K k Ω hp hU C₁ hC₁ L π) (sum_projection_smul_eq_zero₂ p K k Ω hp hU C₂ hC₂ L π) c X Y
    (fun i => by cases i with
      | inl k => exact (hxy₀ k).1
      | inr jk => exact (hxy jk.1 jk.2).1)
    (fun i => by cases i with
      | inl k => exact (hxy₀ k).2
      | inr jk => exact (hxy jk.1 jk.2).2) h0
  rw [hsplit] at h1
  have hm1 : ((π (-1) : L) : Ω) = -1 := by
    rw [show (-1 : Ω) = (-1 : L) • (1 : Ω) by simp, map_smul, hπ1]; simp
  simp only [c, Sum.elim_inl, Sum.elim_inr, hm1, neg_one_smul, Finset.sum_neg_distrib] at h1
  refine ⟨fun j => π (e j), ?_⟩
  simp only [hu', Finset.smul_sum]
  exact neg_add_eq_zero.1 h1

end PadicSections.G.Mv
