import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.InvertibleMatrixContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem ord_ne_top (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s₀ : ℂ) (h0 : f s₀ ≠ 0) (s₁ : ℂ) : analyticOrderAt f s₁ ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have hA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  exact h0 (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s₁) h (Set.mem_univ s₀))

theorem Gamma_complex_ne_zero_of_re_pos (w : ℂ) (h : 0 < w.re) : Gammaℂ w ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos h) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

section
variable (𝕜 : Type) [RCLike 𝕜]

theorem iL_ne_zero_of_re_pos (x : CharacterEntry) (h : 0 < x.2.re) : iL 𝕜 x ≠ 0 := by
  unfold iL
  split_ifs
  · exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp; positivity))
  · refine inv_ne_zero (Gamma_complex_ne_zero_of_re_pos _ ?_)
    have : ((wt 𝕜 x.1 : ℂ) / 2).re = (wt 𝕜 x.1 : ℝ) / 2 := by
      rw [show ((wt 𝕜 x.1 : ℂ) / 2) = (((wt 𝕜 x.1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [add_re, this]; positivity

theorem exists_EL_ne_zero (T : Multiset CharacterEntry) : ∃ s, GaussianGammaProductLeft 𝕜 T s ≠ 0 := by
  have hR : ∃ R : ℝ, ∀ x ∈ T, 0 < R + x.2.re := by
    induction T using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons a T ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨max R (1 - a.2.re), fun x hx => ?_⟩
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · have := le_max_right R (1 - x.2.re); linarith
      · have := le_max_left R (1 - a.2.re); have := hR x hx; linarith
  obtain ⟨R, hR⟩ := hR
  refine ⟨R, ?_⟩
  unfold GaussianGammaProductLeft
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, h⟩ := Multiset.mem_map.1 h0
  exact mul_ne_zero (exp_ne_zero _) (iL_ne_zero_of_re_pos 𝕜 _ (by simpa using hR x hx)) h
end

section
variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula (lastRowMatrix₃ det_eta eta_val)

theorem col_zero : (RankinSelbergDefinitions.col m (0 : Fin m → 𝕜) : GL (Fin n) 𝕜) = 1 := by
  apply Units.ext
  ext a b
  simp [RankinSelbergDefinitions.col, uni, blk]

theorem eta_e : eta (Pi.single (Fin.last m) 1 : Fin (m + 1) → 𝕜) = 1 := by
  apply Units.ext
  rw [eta_val (by simp)]
  ext a b
  by_cases h : a = Fin.last m
  · subst h
    simp [lastRowMatrix₃, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [lastRowMatrix₃, h, Matrix.one_apply]

theorem eta_cont : ContinuousOn (eta : (Fin (m + 1) → 𝕜) → GL (Fin (m + 1)) 𝕜) {y | y (Fin.last m) ≠ 0} := by
  refine GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.gm_cont (fun y : Fin (m + 1) → 𝕜 => lastRowMatrix₃ y) ?_ _ fun y hy => ?_
  · refine continuous_pi fun a => continuous_pi fun b => ?_
    unfold lastRowMatrix₃
    split_ifs
    · exact continuous_apply b
    · exact continuous_const
    · exact continuous_const
  · exact (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_eta]; exact (show y (Fin.last m) ≠ 0 from hy).isUnit)

theorem continuousOn_modulus_pow : ContinuousOn (fun p : 𝕜 × ℂ => mp p.1 p.2) {p | p.1 ≠ 0} := by
  unfold mp md
  refine (Complex.continuous_exp.comp_continuousOn ?_)
  refine continuous_snd.continuousOn.mul (continuous_ofReal.comp_continuousOn ?_)
  refine ContinuousOn.log ((continuous_fst.norm.pow _).continuousOn) fun p hp => ?_
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hp)

theorem mp_diff (t : 𝕜) (a : ℂ) : Differentiable ℂ fun s : ℂ => mp t (s - a) := by
  unfold mp
  fun_prop

theorem mp_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]
end

end GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
