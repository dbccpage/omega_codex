import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LocalFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.EpsilonMonomial
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.a5_fac

theorem exists_polynomial_eq_inv_lFactor {x : LocalCorrespondence.LF} {k : ℕ} (V : LocalCorrespondence.WD x k) (Φ : x.W) :
    ∃ p : Polynomial ℂ, p.coeff 0 = 1 ∧ ∀ s, V.WeilDeligneLFactorInv Φ s = p.eval ((x.q : ℂ) ^ (-s)) := by
  obtain ⟨p, hp, h⟩ := ArtinGaloisProofs.e_loc3.inverse_lFactor_eq_polynomial_eval V Φ
  exact ⟨p, by rw [Polynomial.coeff_zero_eq_eval_zero, hp], h⟩

end ArtinGaloisProofs.a5_fac

theorem ArtinGalois.EllipticWhittakerLocal.fac_holds : ArtinGalois.EllipticWhittakerLocal.Fac := by
  unfold ArtinGalois.EllipticWhittakerLocal.Fac ArtinGalois.EllipticWhittakerLocal.FacSt
  intro a εf rr hL hSan x D n m σ τ hm hmn hσ hτ
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr x n σ) (rr x m τ)
  obtain ⟨U', hU'⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  have hLE := hL.2.2.pair x D n m σ τ U U' Φ hm hσ hτ hU hU' hΦ
  by_cases hω : ∃ ω, τ.IsCentralCharacter ω
  · obtain ⟨ω, hω⟩ := hω
    obtain ⟨c, j, hc, h⟩ := ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation ((hLE ω hω).1 hmn)
    refine ⟨U.WeilDeligneLFactorInv Φ, U'.WeilDeligneLFactorInv Φ, U.eps εf Φ D.ψ, hLE, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ, ?_⟩
    have hk : ((ω (-1) : ℂˣ) : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    refine ⟨c / ((ω (-1) : ℂˣ) : ℂ) ^ (n - 1), j, div_ne_zero hc hk, fun s => ?_⟩
    have hs := h s
    rw [div_mul_eq_mul_div, eq_div_iff hk, ← hs]
    ring
  · refine ⟨U.WeilDeligneLFactorInv Φ, U'.WeilDeligneLFactorInv Φ, fun _ => 1, fun ω h => absurd ⟨ω, h⟩ hω,
      ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ, ⟨1, 0, one_ne_zero, fun s => by simp⟩⟩
