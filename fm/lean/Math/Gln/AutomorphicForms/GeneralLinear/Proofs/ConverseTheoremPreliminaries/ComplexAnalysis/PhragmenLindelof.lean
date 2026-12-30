import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville

open Complex Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PhragmenLindelofBound
open GeneralLinearForms.ConverseTheoremPreliminaries

lemma pw (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (N : ℕ) :
    x ^ N ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (c * x) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le hx) N
  have hf : (0 : ℝ) < N.factorial := by positivity
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc x ^ N * c ^ N = c ^ N * x ^ N := by ring
    _ ≤ _ := h
    _ = _ := by ring

lemma bd (E : ℂ → ℂ) (A C : ℝ) (hA : 0 < A) (hE : IsEntireFiniteOrderInStrips E) (h : ∀ s : ℂ, A ≤ |s.re| → ‖E s‖ ≤ C) (z : ℂ) :
    ‖E z‖ ≤ C := by
  by_cases hz : A ≤ |z.re|
  · exact h z hz
  rw [not_le] at hz
  obtain ⟨K, ρ, hK⟩ := hE.2 A
  obtain ⟨N, hN⟩ := exists_nat_ge ρ
  have hz' := abs_lt.1 hz
  have hc : 0 < Real.pi / (4 * A) := by positivity
  generalize hcd : Real.pi / (4 * A) = c at hc
  refine PhragmenLindelof.vertical_strip (a := -A) (b := A) hE.1.diffContOnCl
    ⟨c, ?_, ((N.factorial : ℝ) / c ^ N) * Real.exp (c * (1 + A)), ?_⟩
    (fun w hw => h w (by rw [hw, abs_neg, abs_of_pos hA])) (fun w hw => h w (by rw [hw, abs_of_pos hA]))
    hz'.1.le hz'.2.le
  · have : A - -A = 2 * A := by ring
    rw [this, ← hcd]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  · refine Asymptotics.IsBigO.of_bound |K| (Filter.eventually_inf_principal.2
      (Filter.Eventually.of_forall fun w hw => ?_))
    have hw' : |w.re| ≤ A := (abs_lt.2 hw).le
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine (hK w hw').trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
    have h0 := norm_nonneg w
    have h1 : 1 ≤ 1 + ‖w‖ := by linarith
    have h2 : ‖w‖ ≤ A + |w.im| := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
    calc (1 + ‖w‖) ^ ρ ≤ (1 + ‖w‖) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hN
      _ = (1 + ‖w‖) ^ N := Real.rpow_natCast _ _
      _ ≤ (1 + A + |w.im|) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (c * (1 + A + |w.im|)) := pw c _ hc (by positivity) N
      _ = _ := by rw [mul_add c, Real.exp_add]; ring

theorem main : EntireBoundedOffStripIsConstant := by
  intro E σ C hE h
  refine ⟨E 0, fun s => ?_⟩
  have hb : ∀ z, ‖E z‖ ≤ C := bd E (max σ 1) C (lt_max_of_lt_right one_pos) hE
    (fun s hs => h s ((le_max_left _ _).trans hs))
  exact hE.1.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; exact hb z⟩) s 0

end GeneralLinearForms.Proofs₂.PhragmenLindelofBound
