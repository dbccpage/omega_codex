import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DualFactorNonvanishing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.a5x_pole
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem gen_of (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (W : x.G n → ℂ)
    (hW : W ∈ σ.Wh ψ) (h0 : W ≠ 0) : σ.Generic :=
  (LocalCorrespondence.generic_induced_data_holds.gen x n σ ψ hc h1).2 ⟨W, LocalCorrespondence.generic_induced_data_holds.wh x n σ ψ ▸ hW, h0⟩

theorem psi_inv (D : LocalCorrespondence.Ms x) : Continuous ⇑(D.ψ⁻¹) ∧ D.ψ⁻¹ ≠ 1 := by
  refine ⟨?_, inv_ne_one.2 D.ne⟩
  have : (⇑(D.ψ⁻¹) : x.K → Circle) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply D.ψ a
  rw [this]
  exact D.cont.comp continuous_neg

theorem rankinSelberg_integral_eq_zero_of_eq_zero (D : LocalCorrespondence.Ms x) (W : x.G n → ℂ) (W' : x.G m → ℂ) (h : W = 0 ∨ W' = 0) (j : ℕ) (s : ℂ) :
    LocalCorrespondence.RankinSelbergIntegralLowerRank D j W W' s = 0 := by
  rcases h with rfl | rfl <;> simp [LocalCorrespondence.RankinSelbergIntegralLowerRank, LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.ev]

theorem gen_both (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (hmn : m < n) (P Pd ε : ℂ → ℂ)
    (hLE : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε) : σ.Generic ∧ τ.Generic := by
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x m τ
  obtain ⟨⟨Ψ, hΨ, ⟨-, c, hc⟩⟩, -, -⟩ := (hLE ω hω).1 hmn
  have : Ψ ≠ 0 := by
    rintro rfl
    have := hc ((c + 1 : ℝ) : ℂ) (by simp)
    simp at this
  by_contra hne
  refine this ?_
  revert hΨ
  refine fun hΨ => (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_) hΨ)
  rintro _ ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  funext s
  refine rankinSelberg_integral_eq_zero_of_eq_zero D W W' ?_ 0 s
  by_contra! h0
  exact hne ⟨gen_of σ D.ψ D.cont D.ne W hW h0.1, gen_of τ D.ψ⁻¹ (psi_inv D).1 (psi_inv D).2 W' hW' h0.2⟩

theorem exists_eval_polynomial_of_normal_form (P : ℂ → ℂ) (h : ∃ p : Polynomial ℂ, p.coeff 0 = 1 ∧ ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) :
    ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ P = AutomorphicRepresentationsGL.evq x.v p := by
  obtain ⟨p, h0, h1⟩ := h
  exact ⟨p, by rw [← Polynomial.coeff_zero_eq_eval_zero, h0], funext h1⟩

theorem exists_poly_linv_eq_evq (V : LocalCorrespondence.WD x n) (Φ : x.W) : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ V.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v p := by
  obtain ⟨p, h0, h1⟩ := ArtinGaloisProofs.e_loc3.inverse_lFactor_eq_polynomial_eval V Φ
  exact ⟨p, h0, funext h1⟩

theorem second_eq (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (hm : 0 < m) (hmn : m < n) (P Pd Q Qd ε η : ℂ → ℂ)
    (hP : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ P = AutomorphicRepresentationsGL.evq x.v p) (hPd : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ Pd = AutomorphicRepresentationsGL.evq x.v p)
    (hQ : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ Q = AutomorphicRepresentationsGL.evq x.v p) (hQd : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ Qd = AutomorphicRepresentationsGL.evq x.v p)
    (hε : ∀ s, ε s ≠ 0) (hη : ∀ s, η s ≠ 0) (h : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε) (h' : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ Q Qd η) : Pd = Qd := by
  obtain ⟨p, p0, rfl⟩ := hP
  obtain ⟨pd, pd0, rfl⟩ := hPd
  obtain ⟨q, q0, rfl⟩ := hQ
  obtain ⟨qd, qd0, rfl⟩ := hQd
  rw [(LocalCorrespondence.Fin1.functional_equation_property x D.ψ n m σ τ p pd q qd ε η hm hmn.le ((LocalCorrespondence.Fin1.aux_term_four x D n m σ τ _ _ _).1 h)
    ((LocalCorrespondence.Fin1.aux_term_four x D n m σ τ _ _ _).1 h') p0 pd0 q0 qd0 hε hη).2.1]

end ArtinGaloisProofs.a5x_pole
