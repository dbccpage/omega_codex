import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.RayDerivatives
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Rays

noncomputable section

namespace FormsAsCovers.Summit.Height.Metric

open Filter Topology Matrix Finset
open Real (exp log exp_pos)
open FormsAsCovers.Near.Copy (whole isWhole)
open FormsAsCovers.Graph
open Grand.Limit hiding Tame

variable {P : Type} [Divisors P] {k : ℕ} [NeZero k] {z W : P → ℝ} {Z : Set P} {c : ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P} (hz : IsConvex z ∧ ∀ p, 0 ≤ z p)
include hz

theorem exists_soft {X : Fin k → P → ℝ} (d : ∀ j, IsDivisor (X j)) : ∃ y, IsDivisor y ∧ (∀ q, z q = 0 → IsGreatest (.range (X · q)) (y q)) ∧
    ∀ q, 0 < z q → exp (y q / z q) = ∑ j, exp (X j q / z q) := by
  have top : IsDivisor (univ.sup' univ_nonempty X) := sup'_induction _ _ (fun _ a _ b => a.max b) fun j _ => d j
  have most (q) : IsGreatest (.range (X · q)) (univ.sup' univ_nonempty X q) :=
    ⟨by simpa [eq_comm] using exists_mem_eq_sup' univ_nonempty (X · q), Set.forall_mem_range.2 fun j => le_sup' X (mem_univ j) q⟩
  generalize univ.sup' _ X = m at top most
  have sum := sum_mem (t := univ) fun j _ => on_exp (hz := hz) (S := {q | 0 < z q}) (φ := fun q => (X j q - m q) / z q) ((d j).sub top) fun q p =>
    ⟨p, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((most q).2 ⟨j, rfl⟩)) (hz.2 q), (mul_div_cancel₀ _ (ne_of_gt p)).symm⟩
  rw [sum_fn] at sum
  have one (q) : 1 ≤ ∑ j, exp ((X j q - m q) / z q) := let ⟨j, e⟩ := (most q).1; le_trans (by simp [e]) (single_le_sum (fun _ _ => (exp_pos _).le) (mem_univ j))
  obtain ⟨f, ⟨-, div⟩, e⟩ := on_comp sum one_pos (fun q _ => one q) fun _ p => Real.contDiffAt_log.2 p.ne'
  refine ⟨_, top.add div, fun q e => by simpa [e] using most q, fun q p => ?_⟩
  rw [add_div, mul_div_cancel_left₀ _ p.ne', e q p, Real.exp_add, Real.exp_log (one_pos.trans_le (one q)), mul_sum]
  simp [← Real.exp_add, sub_div]

theorem exists_lattice (F : Flags c z W Z g Θ) (firm : IsRelativelyCompactInGL fun q : Z => g q) : ∃ y ∈ (whole P).Div, (∀ j, F.X j ≤ y) ∧ (∀ q ∈ Z, z q = 0 → y q = F.η q) ∧
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ q, q ∈ Z ∧ 0 < z q ∧ L * z q < W q → |log (gain (g q)⁻¹ (F.p q)) - (y q - F.η q) / z q| ≤ ε ∧
      ∀ j, letI r := ‖((g q)⁻¹ *ᵥ F.p q) j‖ ^ 2 / sqLen ((g q)⁻¹ *ᵥ F.p q); |exp ((F.X j q - y q) / z q) - r| ≤ ε * r + exp (-(W q / z q) / 2) := by
  obtain ⟨y, div, finite, soft⟩ := exists_soft hz fun j => isWhole.div.1 (F.div_X j)
  refine ⟨y, isWhole.div.2 div, fun j q => ?_, fun q m e => (finite q e).unique (F.η_max m e), fun ε pos => ?_⟩
  · obtain e | p := (hz.2 q).eq_or_lt
    · exact (finite q e.symm).2 ⟨j, rfl⟩
    exact (div_le_div_iff_of_pos_right p).1 (Real.exp_le_exp.1 (soft q p ▸ single_le_sum (f := fun j => exp (F.X j q / z q)) (fun _ _ => (exp_pos _).le) (mem_univ j)))
  let 𝓕 := (atTop : Filter ℕ).bind fun L => 𝓟 {q | q ∈ Z ∧ 0 < z q ∧ L * z q < W q}
  have all {p : P → Prop} : (∀ᶠ q in 𝓕, p q) ↔ ∀ᶠ L : ℕ in atTop, ∀ q, q ∈ Z ∧ 0 < z q ∧ L * z q < W q → p q := .rfl
  have deep : Tendsto (fun q => W q / z q) 𝓕 atTop := tendsto_atTop.2 fun b => all.2 ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).mono fun _ l _ h =>
    l.trans ((le_div_iff₀ h.2.1).2 h.2.2.le))
  have root := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp deep).atBot_div_const two_pos)
  obtain ⟨a, pa, _, low⟩ := firm.inv.gains
  let ρ (j q) := ‖((g q)⁻¹ *ᵥ F.p q) j‖ ^ 2 / sqLen (F.p q)
  let r (j q) := ‖((g q)⁻¹ *ᵥ F.p q) j‖ ^ 2 / sqLen ((g q)⁻¹ *ᵥ F.p q)
  let θ (j q) := exp (-((min (F.η q - F.X j q) (W q) - min (-z q * log (ρ j q)) (W q)) / z q))
  let s (q) := exp ((y q - F.η q) / z q - log (gain (g q)⁻¹ (F.p q)))
  have one (j) : Tendsto (θ j) 𝓕 (𝓝 1) := Real.continuous_exp.comp' continuous_neg |>.tendsto' 0 1 (by simp) |>.comp <|
    _root_.Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ p => all.2 (Eventually.mono (F.X_near j δ p) fun _ k q h => mem_closedBall_zero_iff.2 (by
      rw [norm_div, Real.norm_of_nonneg h.2.1.le, div_le_iff₀ h.2.1]; exact k q ⟨h.1, h.2.1⟩ h.2.2))
  have key : ∀ᶠ q in 𝓕, (∑ j, exp ((F.X j q - y q) / z q) = 1 ∧ ∑ j, r j q = 1) ∧
      ∀ j, |s q * exp ((F.X j q - y q) / z q) - θ j q * r j q| ≤ (1 + θ j q) / a * exp (-(W q / z q) / 2) * exp (-(W q / z q) / 2) := all.2 <| .of_forall fun _ q ⟨m, p, _⟩ => by
    have ne (j) := ((F.ne m p).2 j).2
    have p0 : F.p q ≠ 0 := fun e => ne 0 (by simp [e])
    have x := len_pos (Function.ne_iff.2 ⟨0, ne 0⟩); have := len_pos p0; have le : a ≤ gain (g q)⁻¹ (F.p q) := (low ⟨q, m⟩ _ p0).1
    refine ⟨⟨by simp [sub_div, Real.exp_sub, ← sum_div, ← soft q p], (sum_div ..).symm.trans (div_self x.ne')⟩, fun j => ?_⟩
    have pρ : 0 < ρ j q := by have := norm_pos_iff.2 (ne j); positivity
    have cut (u) : exp (-min u (W q) / z q) = max (exp (-u / z q)) (exp (-W q / z q)) := Antitone.map_min (f := fun u => exp (-u / z q)) fun _ _ _ => by dsimp; gcongr
    have same : max (exp (-(F.η q - F.X j q) / z q)) (exp (-W q / z q)) = θ j q * max (exp (-(-z q * log (ρ j q)) / z q)) (exp (-W q / z q)) := by
      rw [← cut, ← cut, ← Real.exp_add]; congr 1; ring
    rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ p.ne', Real.exp_log pρ] at same
    have t : 0 < θ j q := exp_pos _
    have near : |exp (-(F.η q - F.X j q) / z q) - θ j q * ρ j q| ≤ (1 + θ j q) * exp (-W q / z q) := by
      have := exp_pos (-(F.η q - F.X j q) / z q); have w := exp_pos (-W q / z q); have := mul_pos t w; have := mul_pos t pρ
      rw [mul_max_of_nonneg _ _ t.le] at same; rw [one_add_mul]; clear_value θ ρ; grind
    refine le_of_eq_of_le (.trans (congrArg _ ?_) ((abs_div ..).trans (congrArg _ (abs_of_pos (pa.trans_le le))))) ((div_le_div₀ (by positivity) near pa le).trans_eq ?_)
    · simp only [s, Real.exp_sub, Real.exp_log (pa.trans_le le), neg_sub, sub_div]; simp only [r, ρ, gain]; field_simp
    · rw [mul_assoc, ← Real.exp_add, add_halves, neg_div]; ring
  have rest (j) := (((one j).const_add 1).div_const a).mul root
  have up (j q) : 0 ≤ r j q := div_nonneg (sq_nonneg _) (len_nonneg _)
  have lim : Tendsto s 𝓕 (𝓝 1) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (key.mono fun q ⟨⟨x, y⟩, k⟩ => ?_)
      ((tendsto_finsetSum univ fun j _ => ((rest j).mul root).add ((one j).sub_const 1).abs).mono_right (by simp)))
    refine le_of_eq_of_le (congrArg _ ?_) (norm_sum_le_of_le _ fun j _ => norm_add_le_of_le (E := ℝ) (k j) (show |(θ j q - 1) * r j q| ≤ _ from ?_))
    · simp only [sub_mul, sub_add_sub_cancel, sum_sub_distrib, ← mul_sum, x, y, mul_one]
    · rw [abs_mul, abs_of_nonneg (up j q)]; exact mul_le_of_le_one_right (abs_nonneg _) (y ▸ single_le_sum (fun j _ => up j q) (mem_univ j))
  refine all.1 ?_
  filter_upwards [key, (lim.log one_ne_zero).abs.eventually_le_const (u := ε) (by simpa), eventually_all.2 fun j =>
    ((((one j).div lim one_ne_zero).sub_const 1).abs.eventually_le_const (u := ε) (by simpa)).and (((rest j).div lim one_ne_zero).eventually_le_const (u := 1) (by simp))] with q k small each
  refine ⟨by rwa [Real.log_exp, abs_sub_comm] at small, fun j => (abs_sub_le _ (θ j q / s q * r j q) _).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))⟩
  · rw [← sub_one_mul, abs_mul, abs_of_nonneg (up j q)]; exact mul_le_mul_of_nonneg_right (each j).1 (up j q)
  have p : 0 < s q := exp_pos _
  rw [div_mul_eq_mul_div, sub_div' p.ne', abs_div, abs_of_pos p, div_le_iff₀' p, mul_comm _ (s q)]
  exact (k.2 j).trans (mul_le_mul_of_nonneg_right ((div_le_one p).1 (each j).2) (exp_pos _).le)

end FormsAsCovers.Summit.Height.Metric
