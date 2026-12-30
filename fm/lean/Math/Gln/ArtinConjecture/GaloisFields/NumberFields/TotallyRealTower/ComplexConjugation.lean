import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.GlobalCharacter
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.RamifiedCharacter
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.CharacterField
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PlaceRepresentatives

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma cc_zero (F0 : Fld) (hTR : TotReal F0) {l : ℕ} (ψ : AbsGaloisRat → ZMod l)
    (hadd : ∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b) (I : Finset (Qb →+* ℂ))
    (hI : ∀ φ : Qb →+* ℂ, ∃ φ0 ∈ I, ∀ x ∈ F0, φ x = φ0 x)
    (h0 : ∀ φ0 ∈ I, ∀ g ∈ DecompositionGroupAt₂ F0 (.inr φ0), ψ g = 0) : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ψ c = 0 := by
  intro c hc
  have hcF : c ∈ Gal F0 := CharactersWithLocalConditions.mem_Gal.2 fun x hx => hTR c hc x hx
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨φ0, hφ0, hag⟩ := hI φ
  letI : Algebra Qb ℂ := φ0.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ' : Qb →ₐ[ℚ] ℂ := φ.toRatAlgHom
  let τ : AbsGaloisRat := ψ'.restrictNormal' Qb
  have hτ : ∀ x, φ0 (τ x) = φ x := fun x => ψ'.restrictNormal_commutes Qb x
  have hτF : τ ∈ Gal F0 := CharactersWithLocalConditions.mem_Gal.2 fun x hx => φ0.injective (by rw [hτ, hag x hx])
  set c0 : AbsGaloisRat := τ * c * τ⁻¹
  have hc0 : ∀ z, φ0 (c0 z) = star (φ0 z) := fun z => by
    simp only [c0, AlgEquiv.mul_apply]
    rw [hτ, hφ, ← hτ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hcc : ccOf φ0 = c0 := by
    have hs := Classical.epsilon_spec (p := fun c : AbsGaloisRat => ∀ z, φ0 (c z) = star (φ0 z)) ⟨c0, hc0⟩
    ext z
    exact φ0.injective (by rw [hc0]; exact hs z)
  have hc0F : c0 ∈ Gal F0 := (Gal F0).mul_mem ((Gal F0).mul_mem hτF hcF) ((Gal F0).inv_mem hτF)
  have hz : ψ c0 = 0 := h0 φ0 hφ0 c0 ⟨by rw [← hcc]; exact Subgroup.mem_zpowers _, hc0F⟩
  have := psi_conj hadd hτF hc0F
  have e : τ⁻¹ * c0 * τ = c := by simp [c0, mul_assoc]
  rw [e] at this
  rw [this, hz]

end ArtinGaloisProofs.b1_b21
