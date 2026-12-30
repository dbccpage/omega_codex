import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleSimilitude.Congruence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties Matrix

theorem automorphismMatrixIsSimilitude_of (hMx1 : TorsionMapsHaveIntegralMatrices) (hS2 : S2) : AutomorphismMatrixIsSimilitude := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι Ψ hne hζ hTl σ
  have hσ := (hT.o4 σ).1
  have hσ' := (hT.o4 σ⁻¹).1
  obtain ⟨g, hgl, hgu, hgi⟩ := PadicSections.G.MatrixOfAutomorphism.gl_ex hMx1 T ι hTl.1 hTl.2.1 σ hσ hσ'
  obtain ⟨χ, hχ0, hχ⟩ := PadicSections.G.LAdicCyclotomicCharacter.cyc hζ σ
  let gZ : Matrix n n ℤ_[l] := fun i j => ⟨g i j, hgi i j⟩
  have hgZ : gZ.map ((↑) : ℤ_[l] → ℚ_[l]) = g := by ext i j; rfl
  have hsig : ∀ j A B, A ∈ T.TorsionPreimageSubgroup (l ^ j) → B ∈ T.TorsionPreimageSubgroup (l ^ j) →
      σ (T.ee (l ^ j) A B) = T.ee (l ^ j) (σ • A) (σ • B) := fun j A B hA hB =>
    (hS2 p K k Ω hp hU h T hT (l ^ j)
      (PadicSections.G.TateModuleExistenceStatement.not_dvd_pow hp Fact.out hne j)).2.2.2.2.1 σ A B hA hB
  have hcong := PadicSections.G.MulVecCongruence.cong ι Ψ hTl hζ σ gZ (hgZ ▸ hgl) hsig χ hχ
  have key : ∀ x y : n → ℤ_[l], (gZ *ᵥ x) ⬝ᵥ Ψ *ᵥ (gZ *ᵥ y) - χ * (x ⬝ᵥ Ψ *ᵥ y) =
      x ⬝ᵥ (gZᵀ * Ψ * gZ - χ • Ψ) *ᵥ y := by
    intro x y
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec x gZᵀ, vecMul_transpose]
  have hZ : gZᵀ * Ψ * gZ = χ • Ψ := by
    rw [← sub_eq_zero]
    ext i i'
    apply PadicSections.G.PadicSpanTelescoping.eq_zero_of_all
    intro j
    have := hcong j (Pi.single i 1) (Pi.single i' 1)
    rw [key] at this
    simpa [mulVec_single_one, single_one_dotProduct] using this
  refine ⟨g, hgl, hgu, (χ : ℚ_[l]), fun h0 => hχ0 (Subtype.ext h0), ?_⟩
  have hmap : gᵀ * Ψq Ψ * g = (gZᵀ * Ψ * gZ).map PadicInt.Coe.ringHom := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rw [← hgZ]
    rfl
  rw [hmap, hZ]
  ext i i'
  simp [Ψq]
  rfl

end ZarhinThetaJacobians
end G
end PadicSections
