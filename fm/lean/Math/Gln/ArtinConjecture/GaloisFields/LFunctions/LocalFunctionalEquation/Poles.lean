import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DualFactorNonvanishing
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DualFactorUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.EpsilonMonomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.x4pole_holds : ArtinGalois.EllipticWhittakerLocal.X4pole := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4pole ArtinGalois.EllipticWhittakerLocal.X4poleSt
  intro a εf rr hL x D n r σ σ' hr hrn hT hB P Pd ε hLE hN w hw
  obtain ⟨hP, hPd, c, j, hc, hε⟩ := hN
  obtain ⟨g1, g2⟩ := ArtinGaloisProofs.a5x_pole.gen_both D σ σ' hrn P Pd ε hLE
  obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
  obtain ⟨U, hU⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).ten x n r (rr x n σ) (rr x r σ')
  obtain ⟨U', hU'⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).dual x (n * r) U
  have hp := hL.2.2.pair x D n r σ σ' U U' Φ hr g1 g2 hU hU' hΦ
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x r σ'
  obtain ⟨c', j', hc', hε'⟩ := ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation ((hp ω hω).1 hrn)
  have hq0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by linarith [ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x])
  have e0 : ∀ s, ε s ≠ 0 := fun s => by
    rw [hε]; exact mul_ne_zero hc (zpow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq0]))
  have e1 : ∀ s, U.eps εf Φ D.ψ s ≠ 0 := fun s h => by
    have := hε' s
    rw [h, mul_zero] at this
    exact mul_ne_zero hc' (zpow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq0])) this.symm
  rw [ArtinGaloisProofs.a5x_pole.second_eq D σ σ' hr hrn P Pd _ _ ε _ (ArtinGaloisProofs.a5x_pole.exists_eval_polynomial_of_normal_form P hP) (ArtinGaloisProofs.a5x_pole.exists_eval_polynomial_of_normal_form Pd hPd)
    (ArtinGaloisProofs.a5x_pole.exists_poly_linv_eq_evq U Φ) (ArtinGaloisProofs.a5x_pole.exists_poly_linv_eq_evq U' Φ) e0 e1 hLE hp]
  obtain ⟨K, d, V, t, hV, ht, hS⟩ := hB a εf rr hL
  exact ArtinGaloisProofs.a5x_pole.tensor_dual_lfactor_inv_ne_zero_of_half_le_re hU hT hV ht hS hU' Φ hΦ w hw
