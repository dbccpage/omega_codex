import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.GammaAtInfinity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {π : Form} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {ρ : AutomorphicRepresentation.Rep π.K π.f.n} {φ χ : AutomorphicRepresentation.Fam π.K π.f.n}
  {A : CompletedLFunctionResults.Aux π.K}

theorem local_epsilon_eq_parameter_epsilon (hLLC : LocalCorrespondence.LLC) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : IsRepOf r π ρ φ) (hc : A.c = 1) (w : RamanujanSelberg.Pl π.K) (s : ℂ) :
    epsF π w s = CompletedLFunctionResults.epsAt ε A φ (.inl w) (s + π.x) := by
  have hex : ∃ e : ℂ → ℂ, ∃ a ε r V Φ ψ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ π.IsPar w V ∧
      LocalCorrespondence.LF.deg Φ = -1 ∧ IsStdPsi w ψ ∧ ∀ s : ℂ, e s = V.eps ε Φ ψ (s + π.x) :=
    ⟨_, a, ε, r, φ.fin w, A.Φ w, A.ψ w, hL, (hR.fin w _).2 (iso_refl _), A.frob w, aux_std A hc w, fun _ => rfl⟩
  obtain ⟨a', ε', r', V, Φ, ψ, hL', hV, hΦ, hψ, he⟩ := Classical.epsilon_spec hex
  rw [show epsF π w s = V.eps ε' Φ ψ (s + π.x) from he s]
  exact eps_std hLLC hL hL' ((hR.fin w V).1 hV) hΦ (A.frob w) hψ (aux_std A hc w) _

theorem euler_eq (hLW : LocWell) (hT : IsOverTotallyComplexField π) (hR : IsRepOf r π ρ φ) (w : RamanujanSelberg.Pl π.K) (s : ℂ) :
    (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inl w) (s + π.x) := by
  obtain ⟨V, V', Φ, hV, -, hΦ, -, -, he, -, -⟩ := hLW.1 π w hT
  rw [he]
  exact inverse_LFactor_eq_of_iso_of_deg ((hR.fin w V).1 hV) hΦ (A.frob w) _

theorem dual_congr {x : LocalCorrespondence.LF} {n : ℕ} {V U W : LocalCorrespondence.WD x n} (h : V.Iso U) (hd : V.IsDual W) : U.IsDual W := by
  obtain ⟨Y, hN, hρ⟩ := iso_symm h
  obtain ⟨B, h1, h2⟩ := hd
  refine ⟨Matrix.GeneralLinearGroup.mk'' (Y.valᵀ * B.val) ?_, ?_, fun w => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_transpose]
    exact (Matrix.isUnits_det_units Y).mul (Matrix.isUnits_det_units B)
  · show U.Nᵀ * (Y.valᵀ * B.val) = -(Y.valᵀ * B.val * W.N)
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← hN, Matrix.transpose_mul, Matrix.mul_assoc, h1, Matrix.mul_neg,
      Matrix.mul_assoc]
  · show (U.ρ w)ᵀ * (Y.valᵀ * B.val) * W.ρ w = Y.valᵀ * B.val
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← hρ, Matrix.transpose_mul, Matrix.mul_assoc Y.valᵀ,
      Matrix.mul_assoc Y.valᵀ, h2]

set_option maxHeartbeats 800000 in
theorem gamma_eq (hG : WeilDeligneDictionary.Operations) (hLLC : LocalCorrespondence.LLC) (hLW : LocWell) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hT : IsOverTotallyComplexField π)
    (hR : IsRepOf r π ρ φ) (hχ : ∀ w, (φ.fin w).IsDual (χ.fin w)) (hc : A.c = 1) (w : RamanujanSelberg.Pl π.K) (s : ℂ) :
    π.gamma w s = CompletedLFunctionResults.epsAt ε A φ (.inl w) (s + π.x) * CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inl w) (s + π.x) /
      CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inl w) (1 - (s + π.x)) := by
  obtain ⟨V, V', Φ, hV, hd, hΦ, -, -, -, hg, -⟩ := hLW.1 π w hT
  have hi := (hR.fin w V).1 hV
  have e1 := inverse_LFactor_eq_of_iso_of_deg hi hΦ (A.frob w) (s + π.x)
  have e2 := inverse_LFactor_eq_of_iso_of_deg (dual_unique hG (dual_congr hi hd) (hχ w)) hΦ (A.frob w) (1 - (s + π.x))
  rw [hg s, e1, e2, local_epsilon_eq_parameter_epsilon hLLC hL hR hc]
  simp only [CompletedLFunctionResults.InverseLocalLFactor₂]

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
