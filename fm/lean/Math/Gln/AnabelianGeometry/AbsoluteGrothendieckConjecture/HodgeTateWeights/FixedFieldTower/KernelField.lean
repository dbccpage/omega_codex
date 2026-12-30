import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.ArithmeticAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F}
  {M : Type} [Field M] {Ω : Type} [Field Ω] [Algebra M Ω]

abbrev kernelFixedField (π : (Ω ≃ₐ[M] Ω) →* F) : IntermediateField M Ω := IntermediateField.fixedField π.ker

section S
variable {s : G1 →* RingAut Ω}

theorem section_mul_apply (σ τ : G1) (z : Ω) : s (σ * τ) z = s σ (s τ z) := by rw [map_mul]; rfl
theorem semilinear_action_one_apply (z : Ω) : s 1 z = z := by rw [map_one]; rfl
theorem section_apply_inv_apply (σ : G1) (z : Ω) : s σ (s σ⁻¹ z) = z := by rw [← section_mul_apply, mul_inv_cancel, semilinear_action_one_apply]
theorem section_inv_apply_apply (σ : G1) (z : Ω) : s σ⁻¹ (s σ z) = z := by rw [← section_mul_apply, inv_mul_cancel, semilinear_action_one_apply]

variable (hM : ∀ (σ : G1) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z')
include hM

def semilinearConj (σ : G1) (γ : Ω ≃ₐ[M] Ω) : Ω ≃ₐ[M] Ω :=
  { (s σ⁻¹).trans (γ.toRingEquiv.trans (s σ)) with
    commutes' := fun m => by
      obtain ⟨m', hm'⟩ := hM σ⁻¹ m
      show s σ (γ (s σ⁻¹ (algebraMap M Ω m))) = algebraMap M Ω m
      rw [hm', γ.commutes, ← hm', section_apply_inv_apply] }

theorem semilinearConj_apply₂ (σ : G1) (γ : Ω ≃ₐ[M] Ω) (z : Ω) : semilinearConj hM σ γ z = s σ (γ (s σ⁻¹ z)) := rfl

theorem semilinearConj_pi {π : (Ω ≃ₐ[M] Ω) →* F} (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (σ : G1) (γ : Ω ≃ₐ[M] Ω) :
    π (semilinearConj hM σ γ) = ρ1 σ (π γ) :=
  hc σ γ _ fun z => by rw [semilinearConj_apply₂, section_inv_apply_apply]

theorem section_apply_mem_kernelFixedField {π : (Ω ≃ₐ[M] Ω) →* F} (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1) (σ : G1) {z : Ω} (hz : z ∈ kernelFixedField π) :
    s σ z ∈ kernelFixedField π := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro δ hδ
  have h1 : semilinearConj hM σ⁻¹ δ ∈ π.ker := by
    rw [MonoidHom.mem_ker, semilinearConj_pi hM hc, MonoidHom.mem_ker.1 hδ, map_one]
  have h2 := hz _ h1
  rw [semilinearConj_apply₂, inv_inv] at h2
  calc δ (s σ z) = s σ (s σ⁻¹ (δ (s σ z))) := (section_apply_inv_apply σ _).symm
    _ = s σ z := by rw [h2]
end S

variable (π : (Ω ≃ₐ[M] Ω) →* F)

theorem apply_eq_of_mem_kernelFixedField_of_map_eq {γ γ' : Ω ≃ₐ[M] Ω} (h : π γ = π γ') {z : Ω} (hz : z ∈ kernelFixedField π) : γ z = γ' z := by
  have : γ'⁻¹ * γ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have h2 := (IntermediateField.mem_fixedField_iff _ _).1 hz _ this
  rw [AlgEquiv.mul_apply] at h2
  calc γ z = (γ' * γ'⁻¹) (γ z) := by rw [mul_inv_cancel]; rfl
    _ = γ' z := by rw [AlgEquiv.mul_apply, h2]

theorem algEquiv_apply_mem_kernelFixedField (γ : Ω ≃ₐ[M] Ω) {z : Ω} (hz : z ∈ kernelFixedField π) : γ z ∈ kernelFixedField π := by
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro δ hδ
  have h1 : γ⁻¹ * δ * γ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 hδ, mul_one, map_inv, inv_mul_cancel]
  have h2 := hz _ h1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
  calc δ (γ z) = (γ * γ⁻¹) (δ (γ z)) := by rw [mul_inv_cancel]; rfl
    _ = γ z := by rw [AlgEquiv.mul_apply, h2]

variable {π} (hπ : Function.Surjective π)

def kernelQuotientLift (v : F) : Ω ≃ₐ[M] Ω := Function.surjInv hπ v

theorem kernelQuotientLift_pi (v : F) : π (kernelQuotientLift hπ v) = v := Function.surjInv_eq hπ v

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
