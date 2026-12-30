import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.StoneWeierstrass
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ArtinGalois.EllipticWhittakerLocal.unitaryAverageNonzeroClaim_holds : ArtinGalois.EllipticWhittakerLocal.UnitaryAverageNonzeroClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.UnitaryAverageNonzeroClaim ArtinGalois.EllipticWhittakerLocal.UnitaryAverageWhittakerNonzero
  intro N hN
  refine ⟨N * N + 1, ?_⟩
  intro l κ hκ0 _ _ μ hμ _ ψ hψc _ _ ν hν hνl _ v Φ _ hvcd hΦ hdec hW
  have hκ : N * N < κ := by omega
  obtain ⟨C, hC⟩ := ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.decay0 hdec
  obtain ⟨D, hD, hb⟩ := ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.dom hN hκ hC
  have hv : ContinuousOn v {g | IsUnit g.det} := hvcd.continuousOn
  have hb' : ∀ k b, ‖ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.OrthogonalOrbitIntegral μ v k b‖ ≤ D b := fun k b => by
    rw [← ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.phi_eq hΦ k b]; exact hb k b
  have hL := ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.Lam_cont μ hv hψc hD hb'
  have h1 : ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.Lam μ v ψ 1 ≠ 0 := by
    rw [ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.Lam_one μ hΦ ψ, hW]; exact one_ne_zero
  obtain ⟨α, hp, hα, hne⟩ := ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.exists_unitaryEntryPolynomial_integral_mul_ne_zero ν _ hL h1
  exact ⟨α, hp, hα, by rw [ArtinGaloisProofs.UnitaryAverageStoneWeierstrass.W_avg μ ν hv hΦ hψc hD hb' hα]; exact hne⟩
