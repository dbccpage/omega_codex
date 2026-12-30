import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.HaarMeasureIndex
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.EpsilonFromTrace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanDuals
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConvergence.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LaurentPolynomialValue
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier

theorem ev_diff (x : LF) (E : ℤ →₀ ℂ) : Differentiable ℂ (ArtinGaloisProofs.LaurentPolynomialValue.ev x E) := by
  intro s
  unfold ArtinGaloisProofs.LaurentPolynomialValue.ev Finsupp.sum
  refine DifferentiableAt.fun_sum fun k _ => ?_
  exact (((differentiableAt_id.const_mul (k : ℂ)).neg).const_cpow (Or.inl (ArtinGaloisProofs.LaurentPolynomialValue.q_ne x))).const_mul _

theorem eq_of_far {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → f s = g s) : ∀ s, f s = g s := by
  have hfa := hf.differentiableOn.analyticOnNhd (s := Set.univ) isOpen_univ
  have hga := hg.differentiableOn.analyticOnNhd (s := Set.univ) isOpen_univ
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : ((c + 1 : ℝ) : ℂ) ∈ {s : ℂ | c < s.re} := by simp
  have := hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ ((c + 1 : ℝ) : ℂ))
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun s hs => h s hs)
  exact fun s => this (Set.mem_univ s)

theorem poly_ne (p : Polynomial ℂ) (hp : p.coeff 0 = 1) (q' : ℕ) (hq : 1 < (q' : ℝ)) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → p.eval ((q' : ℂ) ^ (-s)) ≠ 0 := by
  have eq : (q' : ℂ) = (((q' : ℝ)) : ℂ) := by norm_cast
  rw [eq]
  generalize hqq : (q' : ℝ) = q at hq ⊢
  have h0 : p.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hp]
  have ht : Filter.Tendsto (fun z => p.eval z) (nhds 0) (nhds 1) := by
    have := p.continuous.tendsto 0; rwa [h0] at this
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (ht.eventually (isOpen_ne.mem_nhds one_ne_zero))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hl : 0 < Real.log q := Real.log_pos hq
  refine ⟨-Real.log δ / Real.log q, fun s hs => hδ' ?_⟩
  rw [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, Real.rpow_def_of_pos hq0]
  calc Real.exp (Real.log q * -s.re) < Real.exp (Real.log δ) := by
        refine Real.exp_lt_exp.2 ?_
        have := (div_lt_iff₀ hl).1 hs
        nlinarith
    _ = δ := Real.exp_log hδ

theorem trm_eq_mul_norm_det_cpow {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K)
    (f : Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) (y : ℝ) (h : GL (Fin N) (w.adicCompletion K) → ℂ)
    (s : ℂ) (g : GL (Fin N) (w.adicCompletion K)) :
    ArtinGalois.HeckeEigenStandardLevel.trm w f (((N : ℝ) - 1) / 2 + y) h s g =
      f g.val * h g * ((‖g.val.det‖ : ℝ) : ℂ) ^ ((s + y) + ((N : ℂ) - 1) / 2) := by
  have hd : g.val.det ≠ 0 := by simpa using (Matrix.GeneralLinearGroup.det g).ne_zero
  have hr : 0 < ‖g.val.det‖ := norm_pos_iff.2 hd
  unfold ArtinGalois.HeckeEigenStandardLevel.trm
  rw [Complex.ofReal_cpow hr.le, mul_right_comm (f g.val) _ (h g), mul_assoc (f g.val * h g),
    ← cpow_add _ _ (by exact_mod_cast hr.ne')]
  congr 2; push_cast; ring

end ArtinGaloisProofs.LocalZetaFourier
