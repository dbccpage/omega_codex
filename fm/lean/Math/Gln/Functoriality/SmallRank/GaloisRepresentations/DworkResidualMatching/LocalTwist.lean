import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.EigenvectorLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily
open DworkFamily.C.TwistEigenLinearAlgebra in
theorem localRepsDifferByTwist_holds : DworkFamily.LocalRepsDifferByTwist := by
  intro p n _ k P ρ₁ ρ₂ hk hP _ h₁ h₂ s₁ s₂ hirr hiso
  obtain ⟨N₁, hN₁, e₁⟩ := s₁
  obtain ⟨N₂, hN₂, e₂⟩ := s₂
  obtain ⟨-, -, h3, h4⟩ := EllipticTateModule.ine
  obtain ⟨φ, hφ⟩ := h3 k P hk hP
  have hN : FiniteDimensional ℚ (N₁ ⊔ N₂ : Fld) := inferInstance
  obtain ⟨hφH, hd⟩ := h4 k (N₁ ⊔ N₂) P φ hk hN hP hφ
  have hIH : Ine P ⊓ Gal k ≤ loc k P := fun g hg => ⟨Ine_le_Dec P hg.1, hg.2⟩
  have hnorm : ∀ g ∈ Ine P ⊓ Gal k, φ⁻¹ * g * φ ∈ Ine P ⊓ Gal k := by
    intro g hg
    have hφD : φ ∈ MulAction.stabilizer G P := hφH.1
    refine ⟨?_, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hφH.2) hg.2) hφH.2⟩
    intro x
    have hgx : g • (φ • x) - φ • x ∈ P := hg.1 (φ • x)
    have : φ⁻¹ • (g • (φ • x) - φ • x) ∈ P := by
      have h5 : φ⁻¹ ∈ MulAction.stabilizer G P := (MulAction.stabilizer G P).inv_mem hφD
      have h6 : φ⁻¹ • P = P := h5
      rw [← h6]
      exact Ideal.smul_mem_pointwise_smul _ _ _ hgx
    simpa [smul_sub, mul_smul] using this
  obtain ⟨X, hX⟩ := hiso
  obtain ⟨μ, Y, a, b, c⟩ := core ρ₁ ρ₂ (loc k P) (Ine P ⊓ Gal k) φ hφH hIH h₁ h₂ hnorm (by
    intro g hg
    obtain ⟨m, i, h, hi, hh, rfl⟩ := hd g hg
    have hhH : h ∈ loc k P := by
      have := (loc k P).mul_mem ((loc k P).inv_mem ((loc k P).mul_mem ((loc k P).pow_mem hφH m) (hIH hi))) hg
      simpa [mul_assoc] using this
    have g1 : h ∈ Gal N₁ := Gal_anti le_sup_left hh
    have g2 : h ∈ Gal N₂ := Gal_anti le_sup_right hh
    exact ⟨m, i, h, hi, hhH, e₁ h hhH g1, e₂ h hhH g2, rfl⟩) hirr X hX
  exact ⟨μ, Y, a, b, c⟩
end DworkFamily
