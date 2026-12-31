import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.PrincipalCompletion
import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.LeftInverse
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CircleModules
set_option autoImplicit false
open scoped TensorProduct

namespace ArtinGaloisProofs.qrmod
noncomputable section
section S1
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus

theorem tensor_eq_zero_of_X_mul_eq_zero (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (hAS : AnnulusQuotModPIsoCircle p) (R : Type) [CommRing R]
    [Algebra (Polynomial ℤ_[p]) R] (hX : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hd : PolynomialVariableImage p R ∣ (p : R))
    (t : AnnulusTensor p R) (ht : AnnulusTensorVariable p R * t = 0) : t = 0 := by
  obtain ⟨hinj, -⟩ := ArtinGalois.TorVanishingStrictness.qFactsC_holds p h7
  letI : Algebra ℤ_[p] R := ((algebraMap (Polynomial ℤ_[p]) R).comp Polynomial.C).toAlgebra
  haveI : Module.Flat ℤ_[p] (Q p) := flat_padicInt_of_annulusQuotModPIsoCircle p hAS hinj
  obtain ⟨lam, hlam⟩ := exists_lam p h7 hAS
  obtain ⟨s, hs⟩ := hd
  rw [AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one] at ht
  refine inj_main (S := ℤ_[p]) (R := R) (Q := Q p) (fun c => rfl) (algebraMap_polynomial_C p) ?_ ?_ t ht
  · intro w hw
    rw [mul_left_eq_rTensor] at hw
    have hinjR : Function.Injective
        (LinearMap.mulLeft ℤ_[p] (algebraMap (Polynomial ℤ_[p]) R Polynomial.X)) :=
      (injective_iff_map_eq_zero _).mpr (fun r hr => hX r hr)
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ hinjR) (hw.trans (map_zero _).symm)
  · intro a w h
    rw [algebraMap_annulus_X] at h
    refine reg_b (algebraMap (Polynomial ℤ_[p]) R Polynomial.X) (X p) (P p) ?_ lam hlam a w h
    intro r q hq
    obtain ⟨b, rfl⟩ := (mem_P p q).1 hq
    have e1 : r ⊗ₜ[ℤ_[p]] ((p : Q p) * b) = ((p : R) * r) ⊗ₜ[ℤ_[p]] b := by
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have e2 : ((p : R) * r) ⊗ₜ[ℤ_[p]] b =
        (algebraMap (Polynomial ℤ_[p]) R Polynomial.X ⊗ₜ[ℤ_[p]] (1 : Q p)) * ((s * r) ⊗ₜ[ℤ_[p]] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc, hs]
      rfl
    rw [e1, e2]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end S1

end
end ArtinGaloisProofs.qrmod

theorem ArtinGalois.PadicHodgeTateDualityStatements.annulusXTorsionFreeCompleteAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.AnnulusXTorsionFreeCompleteAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.AnnulusXTorsionFreeCompleteAllPrimes
  intro q _ h7 hAS R _ _ _ hX hd
  refine ⟨fun y hy => ?_, ?_⟩
  · refine ArtinGaloisProofs.qrmod.compl_noTors (ArtinGalois.AinfAnnulus.AnnulusTensorVariable q R)
      (fun m hm => ArtinGaloisProofs.qrmod.tensor_eq_zero_of_X_mul_eq_zero q h7 hAS R hX hd m hm) y ?_
    convert hy using 2
    simp only [ArtinGalois.AinfAnnulus.AnnulusBaseChangeX, ArtinGalois.AinfAnnulus.ιQ, ArtinGalois.AinfAnnulus.iRC, RingHom.comp_apply]
    rw [PadicHodge.compMap_of]
    rfl
  · convert ArtinGaloisProofs.qrmod.compl_complete (ArtinGalois.AinfAnnulus.AnnulusTensorVariable q R) using 3
    simp only [ArtinGalois.AinfAnnulus.AnnulusBaseChangeX, ArtinGalois.AinfAnnulus.ιQ, ArtinGalois.AinfAnnulus.iRC, RingHom.comp_apply]
    rw [PadicHodge.compMap_of]
    rfl
