import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.GammaUpperBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.InverseGammaHalfPlane
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.GammaFactors.GammaRatioEstimate

open Complex MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireFunctionOrders
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse

theorem gC (A : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℂ, |u.re| ≤ A → 1 ≤ |u.im| → ‖Gammaℂ u‖ ≤ K := by
  obtain ⟨C, hC⟩ := GeneralLinearForms.Proofs₂.DirichletAnalysis_gam1.main
  set m : ℕ := ⌈|A|⌉₊ + 1 with hm
  have hmA : |A| + 1 ≤ (m : ℝ) := by rw [hm]; push_cast; linarith [Nat.le_ceil |A|]
  refine ⟨2 * (2 * Real.pi) ^ |A| * (Real.pi ^ (|A| + m) * Real.exp (|C| * (1 + 2 * (|A| + m)) ^ 2)), by positivity, fun u hu him => ?_⟩
  have huA : |u.re| ≤ |A| := hu.trans (le_abs_self A)
  have hu' := abs_le.1 huA
  have h1 := GeneralLinearForms.Proofs₂.GammaQuotientBound.up m u him
  have hre : (u + m).re = u.re + m := by simp
  have hre1 : 1 ≤ (u + m).re := by rw [hre]; linarith [hu'.1]
  have hre2 : (u + m).re ≤ |A| + m := by rw [hre]; linarith [hu'.2]
  have h2 := GeneralLinearForms.Proofs₂.InverseGammaBound₂.gam_norm (u + m)
  have h3 := hC (2 * (u + m)) (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
  have h2re : (2 * (u + m)).re = 2 * (u + m).re := by simp
  have pi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have b1 : Real.pi ^ (u + m).re ≤ Real.pi ^ (|A| + m) := Real.rpow_le_rpow_of_exponent_le pi1 hre2
  have b2 : ‖Gammaℝ (2 * (u + m))‖ ≤ Real.exp (|C| * (1 + 2 * (|A| + m)) ^ 2) := by
    refine h3.trans (Real.exp_le_exp.2 ?_)
    rw [h2re]
    have e1 : (1 + 2 * (u + ↑m).re) ^ 2 ≤ (1 + 2 * (|A| + m)) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    calc C * (1 + 2 * (u + ↑m).re) ^ 2 ≤ |C| * (1 + 2 * (u + ↑m).re) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (abs_nonneg C)
  have b3 : ‖Gamma u‖ ≤ Real.pi ^ (|A| + m) * Real.exp (|C| * (1 + 2 * (|A| + m)) ^ 2) := by
    refine h1.trans ?_
    rw [h2]
    exact mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
  have b4 : ‖(2 * (Real.pi : ℂ)) ^ (-u)‖ ≤ (2 * Real.pi) ^ |A| := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [neg_re]; linarith [hu'.1])
  rw [Gammaℂ_def, norm_mul, norm_mul]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  exact mul_le_mul (mul_le_mul_of_nonneg_left b4 (by norm_num)) b3 (norm_nonneg _) (by positivity)

theorem gammaComplex_ne_zero_of_one_le_abs_im (u : ℂ) (h : 1 ≤ |u.im|) : Gammaℂ u ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero fun m hm => ?_)
  · rw [Ne, cpow_eq_zero_iff]; intro h0
    have : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    exact this h0.1
  · rw [hm] at h; simp at h; linarith

theorem ar (x a b c : ℕ∞) (ha : a ≠ ⊤) (h : x + a = b + c) (hab : a ≤ b) : c ≤ x := by
  lift a to ℕ using ha
  induction x using ENat.recTopCoe with
  | top => exact le_top
  | coe x =>
    have hb : b ≠ ⊤ := fun hb => by rw [hb] at h; simp at h
    have hc : c ≠ ⊤ := fun hc => by rw [hc] at h; simp at h
    lift b to ℕ using hb; lift c to ℕ using hc
    norm_cast at *
    omega

theorem prod_bd {α : Type} (μ : Multiset α) (f : α → ℂ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ p ∈ μ, ‖f p‖ ≤ K) : ‖(μ.map f).prod‖ ≤ K ^ μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (ih fun p hp => h p (Multiset.mem_cons_of_mem hp)) (h a (Multiset.mem_cons_self _ _)) (norm_nonneg _) (pow_nonneg hK _)

theorem prod_inv (μ : Multiset ℂ) (f : ℂ → ℂ) (h : ∀ p ∈ μ, f p ≠ 0) : (μ.map fun p => (f p)⁻¹).prod * (μ.map f).prod = 1 := by
  rw [← Multiset.prod_map_mul]
  have : (μ.map fun p => (f p)⁻¹ * f p) = μ.map fun _ => (1 : ℂ) := Multiset.map_congr rfl fun p hp => inv_mul_cancel₀ (h p hp)
  rw [this]; simp

theorem analyticOrderAt_comp_one_sub₂ (H : ℂ → ℂ) (s : ℂ) : analyticOrderAt (fun z => H (1 - z)) s = analyticOrderAt H (1 - s) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) s := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun z : ℂ => 1 - z) s ≠ 0 := by simp
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := H) hg hd

theorem main : ConverseTheoremPreliminaries.FiniteOrderInStripsRules → St_quo → EntireContinuationOfFiniteOrder := by
  intro hfo hquo μ μ' Λ Λ' U hΛ hΛ' hU hU0 hF h1 h2
  obtain ⟨_, _, _, hrg, _⟩ := hfo
  have dfl : ∀ {H : ℂ → ℂ}, Differentiable ℂ H → Differentiable ℂ fun z => H (1 - z) := fun hH => hH.comp ((differentiable_const _).sub differentiable_id)
  have hle : ∀ s, analyticOrderAt (rg μ) s ≤ analyticOrderAt Λ s := by
    intro s
    rcases le_total (1 / 2) s.re with hs | hs
    · exact h1 s hs
    · have e1 : analyticOrderAt (fun z => Λ z * rg μ' (1 - z)) s = analyticOrderAt Λ s + analyticOrderAt (rg μ') (1 - s) := by
        rw [← analyticOrderAt_comp_one_sub₂]; exact analyticOrderAt_mul (hΛ.1.analyticAt s) ((dfl (hrg μ').1).analyticAt s)
      have e2 : analyticOrderAt (fun z => U z * Λ' (1 - z) * rg μ z) s = analyticOrderAt Λ' (1 - s) + analyticOrderAt (rg μ) s := by
        have a1 : analyticOrderAt (fun z => U z * Λ' (1 - z)) s = analyticOrderAt U s + analyticOrderAt (fun z => Λ' (1 - z)) s :=
          analyticOrderAt_mul (hU.analyticAt s) ((dfl hΛ'.1).analyticAt s)
        have a2 : analyticOrderAt (fun z => U z * Λ' (1 - z) * rg μ z) s = analyticOrderAt (fun z => U z * Λ' (1 - z)) s + analyticOrderAt (rg μ) s :=
          analyticOrderAt_mul ((hU.mul (dfl hΛ'.1)).analyticAt s) ((hrg μ).1.analyticAt s)
        rw [a2, a1, (hU.analyticAt s).analyticOrderAt_eq_zero.2 (hU0 s), zero_add, analyticOrderAt_comp_one_sub₂]
      have e3 : (fun z => Λ z * rg μ' (1 - z)) = fun z => U z * Λ' (1 - z) * rg μ z := funext hF
      rw [e3, e2] at e1
      refine ar _ _ _ _ (by rw [(hrg μ').2]; exact ENat.coe_ne_top _) e1.symm (h2 (1 - s) (by simp only [sub_re, one_re]; linarith))
  obtain ⟨Q, hQ, hmul, _⟩ := hquo Λ (rg μ) hΛ.1 (hrg μ).1 (fun s => by rw [(hrg μ).2]; exact ENat.coe_ne_top _) hle
  refine ⟨Q, ⟨hQ, fun A => ?_⟩, hmul⟩
  obtain ⟨C, ρ, hC⟩ := hΛ.2 A
  set B0 : ℝ := (μ.map fun p => ‖p‖).sum with hB0
  have hp : ∀ p ∈ μ, ‖p‖ ≤ B0 := fun p hp =>
    Multiset.single_le_sum (fun y hy => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy; exact norm_nonneg _) _ (Multiset.mem_map.2 ⟨p, hp, rfl⟩)
  obtain ⟨K, hK0, hK⟩ := gC (A + B0)
  have hcomp : IsCompact (Set.Icc (-A) A ×ℂ Set.Icc (-(1 + B0)) (1 + B0)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hQ.continuous.continuousOn
  refine ⟨|C| * K ^ μ.card + |B|, ρ, fun s hs => ?_⟩
  have hexp : 1 ≤ Real.exp ((1 + ‖s‖) ^ ρ) := Real.one_le_exp (Real.rpow_nonneg (by positivity) _)
  have hs' := abs_le.1 hs
  rcases le_total (1 + B0) |s.im| with him | him
  · have hu : ∀ p ∈ μ, |(s + p).re| ≤ A + B0 ∧ 1 ≤ |(s + p).im| := fun p hpm => by
      have r1 := (abs_re_le_norm p).trans (hp p hpm)
      have r2 := (abs_im_le_norm p).trans (hp p hpm)
      refine ⟨by rw [add_re]; exact (abs_add_le _ _).trans (add_le_add hs r1), ?_⟩
      rw [add_im]
      have := abs_sub_abs_le_abs_sub s.im (-p.im)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have hQe : Q s = Λ s * (μ.map fun p => Gammaℂ (s + p)).prod := by
      have := prod_inv μ (fun p => Gammaℂ (s + p)) fun p hpm => gammaComplex_ne_zero_of_one_le_abs_im _ (hu p hpm).2
      have hr : rg μ s = (μ.map fun p => (Gammaℂ (s + p))⁻¹).prod := rfl
      rw [hmul s, hr, mul_assoc, this, mul_one]
    rw [hQe, norm_mul]
    have b1 := prod_bd μ (fun p => Gammaℂ (s + p)) K hK0 fun p hpm => hK _ (hu p hpm).1 (hu p hpm).2
    have b2 : ‖Λ s‖ ≤ |C| * Real.exp ((1 + ‖s‖) ^ ρ) := (hC s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖Λ s‖ * ‖(μ.map fun p => Gammaℂ (s + p)).prod‖ ≤ (|C| * Real.exp ((1 + ‖s‖) ^ ρ)) * K ^ μ.card := mul_le_mul b2 b1 (norm_nonneg _) (by positivity)
      _ = |C| * K ^ μ.card * Real.exp ((1 + ‖s‖) ^ ρ) := by ring
      _ ≤ (|C| * K ^ μ.card + |B|) * Real.exp ((1 + ‖s‖) ^ ρ) := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (Real.exp_pos _).le
  · have hmem : s ∈ Set.Icc (-A) A ×ℂ Set.Icc (-(1 + B0)) (1 + B0) := by
      rw [mem_reProdIm]; exact ⟨⟨hs'.1, hs'.2⟩, ⟨(abs_le.1 him).1, (abs_le.1 him).2⟩⟩
    calc ‖Q s‖ ≤ B := hB s hmem
      _ ≤ |B| := le_abs_self B
      _ ≤ |C| * K ^ μ.card + |B| := by have : 0 ≤ |C| * K ^ μ.card := by positivity
                                       linarith
      _ ≤ (|C| * K ^ μ.card + |B|) * Real.exp ((1 + ‖s‖) ^ ρ) := le_mul_of_one_le_right (by positivity) hexp

end GeneralLinearForms.Proofs₂.EntireFunctionOrders
