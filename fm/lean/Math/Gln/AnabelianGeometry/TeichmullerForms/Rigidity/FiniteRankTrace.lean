import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem dualTensorHom_lTensor (W : Submodule k V) (z : TensorProduct k (Dual k V) W) :
    dualTensorHom k V V (W.subtype.lTensor _ z) = W.subtype ∘ₗ dualTensorHom k V W z :=
  LinearMap.congr_fun (dualTensorHom_comp_lTensor W.subtype) z

theorem ker_dualTensorHom : LinearMap.ker (dualTensorHom k V V) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
  obtain ⟨W, _, hW⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {z} (by simp)
  obtain ⟨z, rfl⟩ := hW rfl
  obtain rfl : z = 0 := dualTensorHom_bijective_of_finite_projective_right.1 <| by
    ext y
    simpa [dualTensorHom_lTensor] using LinearMap.congr_fun hz y
  simp

theorem exists_dualTensorHom_eq {a : End k V} (ha : a.HasFiniteRange) :
    ∃ z, dualTensorHom k V V z = a := by
  have : Module.Finite k (LinearMap.range a) := Module.Finite.iff_fg.2 ha
  obtain ⟨z, hz⟩ := dualTensorHom_bijective_of_finite_projective_right.2 a.rangeRestrict
  exact ⟨(LinearMap.range a).subtype.lTensor _ z, by rw [dualTensorHom_lTensor, hz]; rfl⟩

theorem hasFiniteRange_of_mem (W : Submodule k V) [FiniteDimensional k W] {a : End k V}
    (h : ∀ y, a y ∈ W) : a.HasFiniteRange :=
  (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := a.codRestrict W h)).comp_left W.subtype

def finiteRankTrace : End k V →ₗ[k] k := contractLeft k V ∘ₗ (dualTensorHom k V V).leftInverse

theorem finiteRankTrace_smulRight (φ : Dual k V) (y : V) : finiteRankTrace (φ.smulRight y) = φ y :=
  congrArg (contractLeft k V) (LinearMap.leftInverse_apply_of_inj ker_dualTensorHom (φ ⊗ₜ y))

theorem finiteRankTrace_mul_comm {a : End k V} (ha : a.HasFiniteRange) (b : End k V) :
    finiteRankTrace (a * b) = finiteRankTrace (b * a) := by
  obtain ⟨z, rfl⟩ := exists_dualTensorHom_eq ha
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨φ, y⟩ _ => ?_
  have : b * dualTensorHom k V V (φ ⊗ₜ y) = φ.smulRight (b y) := by ext; simp
  rw [this, finiteRankTrace_smulRight]
  exact finiteRankTrace_smulRight (φ ∘ₗ b) y

theorem finiteRankTrace_eq_zero {a : End k V} (ha : a.HasFiniteRange) (h : ∀ y, a (a y) = 0) :
    finiteRankTrace a = 0 := by
  obtain ⟨W, hW⟩ := (LinearMap.ker a).exists_isCompl
  have h₁ : a * Submodule.projection _ _ hW = 0 :=
    LinearMap.ext (Submodule.projection_apply_mem hW)
  have h₂ : Submodule.projection _ _ hW * a = a :=
    LinearMap.ext fun y => Submodule.projection_apply_of_mem_left hW (h y)
  rw [← h₂, ← finiteRankTrace_mul_comm ha, h₁, map_zero]

end MainClauses.AnabelianReciprocity.Forms.Rigidity
