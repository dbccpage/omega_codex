import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnalyticOrderPeriodic

lemma an {A : ℂ → ℂ} (hA : Differentiable ℂ A) (z : ℂ) : AnalyticAt ℂ A z :=
  hA.analyticAt z

lemma ord_shift (A : ℂ → ℂ) (p s : ℂ) :
    analyticOrderAt (fun z => A (z + p)) s = analyticOrderAt A (s + p) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => z + p) s := by fun_prop
  have hg' : deriv (fun z : ℂ => z + p) s ≠ 0 := by simp
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := A) hg hg'

lemma all_top {A : ℂ → ℂ} (hA : Differentiable ℂ A) {z : ℂ} (h : analyticOrderAt A z = ⊤) (y : ℂ) :
    analyticOrderAt A y = ⊤ := by
  rw [analyticOrderAt_eq_top] at h ⊢
  have hn : AnalyticOnNhd ℂ A Set.univ := fun x _ => an hA x
  have := hn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h
  exact Eventually.of_forall fun x => this (Set.mem_univ x)

theorem main : GeneralLinearForms.GammaMultiplicativity.PeriodicQuotientOrderShift := by
  intro A B p hA hB h s k
  by_cases hAt : ∃ z, analyticOrderAt A z = ⊤
  · obtain ⟨z, hz⟩ := hAt
    simp [all_top hA hz]
  by_cases hBt : ∃ z, analyticOrderAt B z = ⊤
  · obtain ⟨z, hz⟩ := hBt
    simp [all_top hB hz]
  push Not at hAt hBt
  have step : ∀ z, analyticOrderAt A (z + p) + analyticOrderAt B z =
      analyticOrderAt A z + analyticOrderAt B (z + p) := by
    intro z
    rw [← ord_shift A p z, ← ord_shift B p z]
    have hA' : AnalyticAt ℂ (fun z => A (z + p)) z := an (by fun_prop) z
    have hB' : AnalyticAt ℂ (fun z => B (z + p)) z := an (by fun_prop) z
    rw [← analyticOrderAt_mul hA' (an hB z), ← analyticOrderAt_mul (an hA z) hB']
    congr 1
    funext x
    exact h x
  choose a ha using fun z => ENat.ne_top_iff_exists.1 (hAt z)
  choose b hb using fun z => ENat.ne_top_iff_exists.1 (hBt z)
  have per : Function.Periodic (fun z => (a z : ℤ) - (b z : ℤ)) p := by
    intro z
    have := step z
    rw [← ha, ← ha, ← hb, ← hb] at this
    have h2 : a (z + p) + b z = a z + b (z + p) := by exact_mod_cast this
    simp only
    omega
  have h3 := per.int_mul k s
  rw [← ha, ← ha, ← hb, ← hb]
  have h4 : a (s + k * p) + b s = a s + b (s + k * p) := by omega
  exact_mod_cast h4

end GeneralLinearForms.Proofs₂.AnalyticOrderPeriodic
