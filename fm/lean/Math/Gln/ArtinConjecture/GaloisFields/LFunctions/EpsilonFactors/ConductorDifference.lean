import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.EpsilonExponent
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.LocalFactorReflection
set_option autoImplicit false
open Polynomial LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.expB

theorem main (hS : ArtinGalois.DualConjugateEpsilonShape.EpsShape) : ArtinGalois.StepConductorPieces.ConductorBoundOfGammaFactors := by
  unfold ArtinGalois.StepConductorPieces.ConductorBoundOfGammaFactors
  intro a ε r hL x N
  refine ⟨N, fun D Φ U U' V V' hΦ hψ _ _ hFE => ?_⟩
  obtain ⟨bU, hbU⟩ := hS a ε r hL x D N U Φ 0 hΦ hψ
  obtain ⟨bV, hbV⟩ := hS a ε r hL x D N V Φ 0 hΦ hψ
  have sU : ∀ s, U.eps ε Φ D.ψ s = bU * ((x.q : ℂ) ^ (-s)) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U := fun s => by
    rw [hbU s, pow_shape]
  have sV : ∀ s, V.eps ε Φ D.ψ s = bV * ((x.q : ℂ) ^ (-s)) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := fun s => by
    rw [hbV s, pow_shape]
  have nU : bU ≠ 0 := by
    have e := sU 0
    rw [neg_zero, Complex.cpow_zero, one_pow, mul_one] at e
    rw [← e]; exact eps_zero_ne hL.2.1 D U Φ
  have nV : bV ≠ 0 := by
    have e := sV 0
    rw [neg_zero, Complex.cpow_zero, one_pow, mul_one] at e
    rw [← e]; exact eps_zero_ne hL.2.1 D V Φ
  obtain ⟨P1, p10, -, hP1⟩ := exists_polynomial_natDegree_le_Linv_eq U Φ
  obtain ⟨P2, p20, -, hP2⟩ := exists_polynomial_natDegree_le_Linv_eq V Φ
  obtain ⟨Q1, q10, q1d, hQ1⟩ := exists_polynomial_natDegree_le_Linv_eq V' Φ
  obtain ⟨Q2, q20, q2d, hQ2⟩ := exists_polynomial_natDegree_le_Linv_eq U' Φ
  obtain ⟨R1, r1N, hR1⟩ := dual_poly x Q1 N q1d q10
  obtain ⟨R2, r2N, hR2⟩ := dual_poly x Q2 N q2d q20
  refine key N _ _ bU bV nU nV P1 P2 R1 R2 p10 p20 r1N r2N fun t ht => ?_
  obtain ⟨s, hs⟩ := q_surj x ht
  have e := hFE s
  rw [sU, sV, hP1, hP2, hQ1, hQ2, hR1, hR2, hs] at e
  have hk : t⁻¹ ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  apply mul_right_cancel₀ hk
  linear_combination e

end ArtinGaloisProofs.expB

theorem ArtinGalois.EpsilonExponentBound.expBC_holds : ArtinGalois.EpsilonExponentBound.ExponentBoundOfEpsilonShape := by
  unfold ArtinGalois.EpsilonExponentBound.ExponentBoundOfEpsilonShape
  exact ArtinGaloisProofs.expB.main
