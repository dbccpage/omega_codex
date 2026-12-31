import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConjugateZeros.EulerFactorConjugate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelGammaFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.Proofs₂.EulerFactorConjugation

theorem dinv {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ZMod m) : conj (χ x) = (χ x)⁻¹ := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    exact (Complex.inv_eq_conj (χ.unit_norm_eq_one u)).symm
  · rw [χ.map_nonunit h]; simp

theorem map_inv_mul_eq_map_conj (l : Multiset ℂ) (d : ℂ) (h : l.map (·⁻¹) = l.map conj) (hd : conj d = d⁻¹) :
    l.map (fun z => (z * d)⁻¹) = (l.map (· * d)).map conj := by
  have : (l.map (· * d)).map conj = (l.map conj).map (· * d⁻¹) := by
    simp only [Multiset.map_map, Function.comp_def, map_mul, hd]
  rw [this, ← h]
  simp only [Multiset.map_map, Function.comp_def, mul_inv]

theorem line (H H' F G : ℂ → ℂ) (c b : ℂ) (hH : Differentiable ℂ H) (hH' : Differentiable ℂ H') (hc : c ≠ 0) (hF : Continuous F) (hG : Continuous G)
    (hne : ∃ s, H s ≠ 0) (heq : ∀ s : ℂ, 2 < s.re → H' s = conj (H (conj s))) (fe : ∀ s, H s * F s = c * exp (b * s) * H' (1 - s) * G s) :
    ∃ κ β : ℝ, 0 < κ ∧ ∀ s : ℂ, s.re = 1 / 2 → ‖F s‖ = κ * Real.exp (β * s.im) * ‖G s‖ := by
  have hK : Differentiable ℂ fun s => conj (H (conj s)) := fun z => by
    have h2 := DifferentiableAt.conj_conj (hH (conj z))
    rw [Complex.conj_conj] at h2
    exact h2
  have all : H' = fun s => conj (H (conj s)) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3) (fun z _ => hH'.analyticAt z) (fun z _ => hK.analyticAt z) ?_
    have : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    exact Filter.mem_of_superset this fun s hs => heq s hs
  have base : ∀ s : ℂ, s.re = 1 / 2 → H s ≠ 0 → ‖F s‖ - ‖c‖ * Real.exp (b * s).re * ‖G s‖ = 0 := by
    intro s hs h0
    have e1 : 1 - s = conj s := by apply Complex.ext <;> simp [hs]; norm_num
    have := congrArg norm (fe s)
    rw [all] at this
    simp only [e1, Complex.conj_conj, norm_mul, RCLike.norm_conj, Complex.norm_exp] at this
    have h1 : 0 < ‖H s‖ := norm_pos_iff.2 h0
    have : ‖H s‖ * (‖F s‖ - ‖c‖ * Real.exp (b * s).re * ‖G s‖) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1.ne'
    · exact h
  have cont : Continuous fun s : ℂ => ‖F s‖ - ‖c‖ * Real.exp (b * s).re * ‖G s‖ := by fun_prop
  have full : ∀ s : ℂ, s.re = 1 / 2 → ‖F s‖ - ‖c‖ * Real.exp (b * s).re * ‖G s‖ = 0 := by
    intro s0 hs0
    have hev : ∀ᶠ z in 𝓝[≠] s0, H z ≠ 0 := by
      rcases (hH.analyticAt s0).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        obtain ⟨s, hs⟩ := hne
        have := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := s0) (g := fun _ => (0 : ℂ)) (fun z _ => hH.analyticAt z) (fun z _ => analyticAt_const) h
        exact hs (congrFun this s)
      · exact h
    have hγc : Continuous fun t : ℝ => s0 + t * I := by fun_prop
    have hγ : Tendsto (fun t : ℝ => s0 + t * I) (𝓝[≠] 0) (𝓝[≠] s0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hγc.tendsto' 0 s0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have t1 : Tendsto (fun t : ℝ => ‖F (s0 + t * I)‖ - ‖c‖ * Real.exp (b * (s0 + t * I)).re * ‖G (s0 + t * I)‖) (𝓝[≠] 0)
        (𝓝 (‖F s0‖ - ‖c‖ * Real.exp (b * s0).re * ‖G s0‖)) :=
      (cont.tendsto s0).comp (hγ.mono_right nhdsWithin_le_nhds)
    have t2 : Tendsto (fun t : ℝ => ‖F (s0 + t * I)‖ - ‖c‖ * Real.exp (b * (s0 + t * I)).re * ‖G (s0 + t * I)‖) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hγ.eventually hev] with t ht
      exact (base _ (by simp [hs0]) ht).symm
    exact tendsto_nhds_unique t1 t2
  refine ⟨‖c‖ * Real.exp (b.re / 2), -b.im, by have := norm_pos_iff.2 hc; positivity, fun s hs => ?_⟩
  have := full s hs
  have e : (b * s).re = b.re / 2 + -b.im * s.im := by rw [Complex.mul_re, hs]; ring
  rw [e, Real.exp_add] at this
  linear_combination this

end GeneralLinearForms.Proofs₂.LevelGammaFactors
