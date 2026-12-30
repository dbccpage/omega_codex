import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingDirichletSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs

lemma nrm {ι : Type} (Q : ι → ℝ) (hQ : ∀ p, 1 ≤ Q p) (f : ι → ℂ) (p : ι) (s : ℂ) :
    ‖f p * (Q p : ℂ) ^ (-s)‖ = ‖f p‖ * Q p ^ (-s.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hQ p])]
  simp

lemma op (x : ℝ) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re

lemma dir {ι : Type} (Q : ι → ℝ) (hQ : ∀ p, 1 ≤ Q p) (f : ι → ℂ) (g : ι → ℝ) (hfg : ∀ p, ‖f p‖ ≤ g p) (C : ℝ)
    (hg : ∀ x : ℝ, 1 < x → Summable (fun p => g p * Q p ^ (-x)) ∧ ∑' p, g p * Q p ^ (-x) ≤ 1 / (x - 1) + C)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {s | 1 < s.re})
    (h2 : ∀ s : ℂ, 2 < s.re → HasSum (fun p => f p * (Q p : ℂ) ^ (-s)) (F s)) :
    Ser Q f F ∧ ∀ s : ℂ, 1 < s.re → ‖F s‖ ≤ 1 / (s.re - 1) + C := by
  have hle : ∀ (s : ℂ) (p : ι), ‖f p * (Q p : ℂ) ^ (-s)‖ ≤ g p * Q p ^ (-s.re) := by
    intro s p
    rw [nrm Q hQ]
    exact mul_le_mul_of_nonneg_right (hfg p) (Real.rpow_nonneg (by linarith [hQ p]) _)
  have hsum : ∀ s : ℂ, 1 < s.re → Summable (fun p => ‖f p * (Q p : ℂ) ^ (-s)‖) := fun s hs =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle s) (hg _ hs).1
  let G : ℂ → ℂ := fun s => ∑' p, f p * (Q p : ℂ) ^ (-s)
  have hd : ∀ x : ℝ, 1 < x → DifferentiableOn ℂ G {s | x < s.re} := by
    intro x hx
    refine differentiableOn_tsum_of_summable_norm (u := fun p => g p * Q p ^ (-x)) (hg x hx).1 ?_ (op x) ?_
    · intro p
      have h0 : (Q p : ℂ) ≠ 0 := by
        have : Q p ≠ 0 := by linarith [hQ p]
        exact_mod_cast this
      exact ((differentiable_id.neg.const_cpow (Or.inl h0)).const_mul (f p)).differentiableOn
    · intro p w hw
      rw [nrm Q hQ]
      exact mul_le_mul (hfg p) (Real.rpow_le_rpow_of_exponent_le (hQ p) (by have : x < w.re := hw; linarith))
        (Real.rpow_nonneg (by linarith [hQ p]) _) (le_trans (norm_nonneg _) (hfg p))
  have hG : DifferentiableOn ℂ G {s | 1 < s.re} := by
    intro s hs
    have hs' : (1 : ℝ) < s.re := hs
    have h1 : (1 : ℝ) < (1 + s.re) / 2 := by linarith
    have h3 : s ∈ {w : ℂ | (1 + s.re) / 2 < w.re} := by
      change (1 + s.re) / 2 < s.re
      linarith
    exact ((hd _ h1).differentiableAt ((op _).mem_nhds h3)).differentiableWithinAt
  have heq : EqOn G F {s | 1 < s.re} := by
    have hc : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
    have h3 : (3 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      change (1 : ℝ) < (3 : ℂ).re
      norm_num
    refine (hG.analyticOnNhd (op 1)).eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd (op 1)) hc h3 ?_
    have h4 : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by
      change (2 : ℝ) < (3 : ℂ).re
      norm_num
    filter_upwards [(op 2).mem_nhds h4] with s hs
    exact (h2 s hs).tsum_eq
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [← heq hs]
    exact (hsum s hs).of_norm.hasSum
  · rw [← heq hs]
    calc ‖G s‖ ≤ ∑' p, ‖f p * (Q p : ℂ) ^ (-s)‖ := norm_tsum_le_tsum_norm (hsum s hs)
      _ ≤ ∑' p, g p * Q p ^ (-s.re) := (hsum s hs).tsum_le_tsum (hle s) (hg _ hs).1
      _ ≤ _ := (hg _ hs).2

lemma den (u : ℝ) (s : ℂ) (hs : 1 < s.re) : s - 1 - u * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma differentiableOn_nl_one_lt_re (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (h0 : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) :
    DifferentiableOn ℂ (nl H u m) {s | 1 < s.re} := by
  intro s hs
  have hs' : (1 : ℝ) < s.re := hs
  have hm : s ∈ {w : ℂ | 0 < w.re} := by
    change (0 : ℝ) < s.re
    linarith
  have h1 : DifferentiableAt ℂ H s := hH.differentiableAt ((op 0).mem_nhds hm)
  have h2 : DifferentiableAt ℂ (deriv H) s := (hH.deriv (op 0)).differentiableAt ((op 0).mem_nhds hm)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (m : ℂ) / (w - 1 - u * I)) s :=
    (differentiableAt_const _).div ((differentiableAt_id.sub_const _).sub_const _) (den u s hs')
  exact (h3.sub (h2.div h1 (h0 s hs'.le))).differentiableWithinAt

lemma neg_logDeriv_div_pole_pow_eq (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (h0 : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0)
    (s : ℂ) (hs : 1 < s.re) : -logDeriv (fun s => H s / (s - 1 - u * I) ^ m) s = nl H u m s := by
  have hm : s ∈ {w : ℂ | 0 < w.re} := by
    change (0 : ℝ) < s.re
    linarith
  have h1 : DifferentiableAt ℂ H s := hH.differentiableAt ((op 0).mem_nhds hm)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w - 1 - u * I) s := (differentiableAt_id.sub_const _).sub_const _
  have h4 := logDeriv_fun_div (f := H) (g := fun w : ℂ => (w - 1 - u * I) ^ m) s (h0 s hs.le) (pow_ne_zero _ (den u s hs)) h1 (h2.pow m)
  rw [h4, logDeriv_fun_pow h2]
  have h3 : logDeriv (fun w : ℂ => w - 1 - u * I) s = 1 / (s - 1 - u * I) := by
    rw [logDeriv_apply]
    congr 1
    simp
  rw [h3]
  unfold nl
  ring

end GeneralLinearForms.Proofs₂.PairGroupingDirichletSeries
