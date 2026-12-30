import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityPeriodicFunction

lemma key (F : ℂ → ℂ) (T : ℂ) (L : ℂ) (hL : L ≠ 0) (hT : T = 2 * Real.pi * I / L) (hF : Function.Periodic F T)
    (w w' : ℂ) (h : exp w = exp w') : F (-w / L) = F (-w' / L) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have : -w' / L = -w / L + n * T := by
    rw [hn, hT]; field_simp; ring
  rw [this]
  exact (hF.int_mul n (-w / L)).symm

theorem main : GeneralLinearForms.GammaMultiplicativity.St_per := by
  intro F q hq hF hper
  have hL0 : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hL : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL0
  have hP : Function.Periodic F (2 * Real.pi * I / (Real.log q : ℂ)) := hper
  have K := key F _ _ hL rfl hP
  refine ⟨fun x => F (-log x / (Real.log q : ℂ)), ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := hx
    apply DifferentiableAt.differentiableWithinAt
    have hg : DifferentiableAt ℂ (fun y => F (-(log (y / x) + log x) / (Real.log q : ℂ))) x := by
      apply (hF _).comp x (f := fun y => -(log (y / x) + log x) / (Real.log q : ℂ))
      apply DifferentiableAt.div_const
      apply DifferentiableAt.neg
      apply DifferentiableAt.add_const
      apply DifferentiableAt.clog (differentiableAt_id.div_const x)
      simp [div_self hx0]
    apply hg.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    have hy0 : y ≠ 0 := hy
    apply K
    rw [exp_add, exp_log hy0, exp_log hx0, exp_log (div_ne_zero hy0 hx0), div_mul_cancel₀ _ hx0]
  · intro s
    have hq0 : (q : ℂ) ≠ 0 := by
      have : q ≠ 0 := by linarith
      exact_mod_cast this
    have h1 : (q : ℂ) ^ (-s) = exp ((Real.log q : ℂ) * (-s)) := by
      rw [cpow_def_of_ne_zero hq0, ofReal_log (by linarith)]
    have h2 := K (log ((q : ℂ) ^ (-s))) ((Real.log q : ℂ) * (-s)) (by rw [exp_log (by rw [h1]; exact exp_ne_zero _), h1])
    show F s = F _
    rw [h2]
    congr 1
    field_simp

end GeneralLinearForms.Proofs₂.RationalityPeriodicFunction
