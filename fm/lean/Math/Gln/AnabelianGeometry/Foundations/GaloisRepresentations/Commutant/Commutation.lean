import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.CommutationStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
theorem LtL_A_cm : GaloisActionCommutes := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S _X k₀ T φ θ ζ ζ' g _hGc hSc hRs σ hσ
  have hcm := hSc.1.cm σ hσ
  obtain ⟨N1, hN1⟩ : ∃ N1 : Matrix (Fin T.w) (Fin T.w) ℚ_[l],
      N1 = epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, (Pic.push (τ σ)) (T.b v) = T.b (M *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2 : Matrix (Fin T.w) (Fin T.w) ℚ_[l],
      N2 = epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, φ (T.b v) = T.b (M *ᵥ v) := ⟨_, rfl⟩
  have hm1 : T.m (τ σ) = N1.map (algebraMap ℚ_[l] ℂ_[l]) := by rw [hN1]; rfl
  have hm2 : T.mt φ = N2.map (algebraMap ℚ_[l] ℂ_[l]) := by rw [hN2]; rfl
  have hq1 : ∀ w, mq T (Pic.push (τ σ)) w = N1 *ᵥ w := fun w => by rw [hN1]; rfl
  have hq2 : ∀ w, mq T φ w = N2 *ᵥ w := fun w => by rw [hN2]; rfl
  have hN : N1 * N2 = N2 * N1 := by
    have h : (N1 * N2).map (algebraMap ℚ_[l] ℂ_[l]) = (N2 * N1).map (algebraMap ℚ_[l] ℂ_[l]) := by
      rw [Matrix.map_mul, Matrix.map_mul, ← hm1, ← hm2]
      exact hcm
    exact Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective h
  show g (some σ) * g none = g none * g (some σ)
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp only [Module.End.mul_apply]
  rw [((hRs _).2 σ hσ), (hRs v).1, ((hRs _).1), ((hRs v).2 σ hσ), hq1, hq2, hq1, hq2,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]

end PadicSections.G.LocalCurveModels
