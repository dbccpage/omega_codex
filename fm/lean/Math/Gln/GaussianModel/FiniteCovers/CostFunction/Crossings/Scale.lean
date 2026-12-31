import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.TestProfileDivisors
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LowCostFlags

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open Plane.Band
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P) {x : ℝ}

irreducible_def reach : ℕ := 51 * ⌈T.exists_isTestProfileCrossing.choose⌉₊ + 1001

variable {T} in
theorem le_reach : 1000 ≤ T.reach := by rw [reach]; omega

def far (x : ℝ) : ℝ := (T.reach - 1) * Real.log x

theorem pow_le_exp_far (l : 1 ≤ x) : x ^ 1000 ≤ Real.exp (T.far x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, far, reach]; gcongr
  exacts [Real.log_nonneg l, by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈T.exists_isTestProfileCrossing.choose⌉₊)]]

theorem far_mem (l : 3 ≤ x) : x⁻¹ ^ 50 ∈ Ioc (0 : ℝ) (1 / 2) ∧ T.exists_isTestProfileCrossing.choose * (1 + Real.log (x⁻¹ ^ 50)⁻¹) ≤ T.far x := by
  have g : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  refine ⟨⟨by positivity, by grw [← l]; norm_num⟩, ?_⟩
  rw [inv_pow, inv_inv, Real.log_pow, far, reach]; generalize T.exists_isTestProfileCrossing.choose = A; push_cast
  nlinarith [Nat.le_ceil A, (Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈A⌉₊)]

theorem exists_crossing_strip (l : 3 ≤ x) {B : P.Band} {h s ℓ : ℝ} (e : B.ψ = stripOn T.H h s ℓ) (hh : h ∈ Icc 0 1) (hs : s ≤ 0) (hl : ℓ ∈ Icc 0 (1 / 2))
    (w : 2 ≤ B.w) : ∃ X : B.Crossing, T.Probes X (x⁻¹ ^ 50) (T.far x) (5 * x⁻¹ ^ 50) := by
  obtain ⟨d, f⟩ := T.far_mem l
  generalize x⁻¹ ^ 50 = δ at d f
  have i (a b : ℝ) : Integrates ((Ioo a b).indicator fun _ => h) (max (b - a) 0 * h) :=
    ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, by simp [integral_indicator]⟩
  have j := (i s (s + ℓ)).sub (i (s + δ) (s + ℓ - δ))
  have m t : (Ioo s (s + ℓ)).indicator (fun _ => h) t ∈ Icc 0 1 := by rw [indicator_apply]; split; exacts [hh, by simp]
  refine (T.exists_isTestProfileCrossing.choose_spec δ d _ f B _ ((Ioo (s + δ) (s + ℓ - δ)).indicator fun _ => h) s hs (e.trans (stripOn_eq _)) ?_ m
    (fun t n => Ioo_subset_Ioo_right (by linarith [Real.log_two_gt_d9, hl.2]) (mem_of_indicator_ne_zero n)) (fun t t' k => ?_) j.1).imp fun X p => p.mono ?_
  · rw [e, T.mass_stripOn hl.1]; linarith [(Nat.ofNat_le_cast.2 w : (2 : ℝ) ≤ B.w), mul_le_of_le_one_left hl.1 hh.2, hl.2]
  · exact indicator_apply_le' (fun n => (indicator_of_mem (show t' ∈ Ioo s (s + ℓ) from
      ⟨by linarith [n.1, (abs_le.1 k).2], by linarith [n.2, (abs_le.1 k).1]⟩) fun _ => h).ge) fun _ => (m t').1
  · simp only [Pi.sub_apply]; rw [j.2, add_sub_cancel_left, max_eq_left hl.1]
    nlinarith [le_max_left (s + ℓ - δ - (s + δ)) 0, hh.1, hh.2, d.1]

open Classical in
irreducible_def crossing (x : ℝ) : T.B.Crossing := if h : ∃ X : T.B.Crossing, T.Probes X (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) then h.choose else T.empty

theorem eventually_isTestProfileCrossing : ∀ᶠ x : ℝ in atTop, T.Probes (T.crossing x) (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) := by
  obtain ⟨Q, q, lip⟩ := exists_lipschitz_const_hump
  filter_upwards [eventually_ge_atTop (2 * Q + 3)] with x l
  suffices h : ∃ X : T.B.Crossing, T.Probes X (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49) by rw [crossing]; split; exacts [h.choose_spec, by contradiction]
  obtain ⟨d, f⟩ := T.far_mem (x := x) (by linarith)
  rw [show x⁻¹ ^ 49 = x * x⁻¹ ^ 50 by have : 0 < x := (by linarith); field_simp]
  generalize x⁻¹ ^ 50 = δ at d f
  have i : Integrates ((Ioo (-1) 1).indicator fun _ => Q * δ) (2 * (Q * δ)) :=
    ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, by rw [integral_indicator measurableSet_Ioo]; norm_num⟩
  have s t (n : halfIntervalBump t ≠ 0) : t ∈ Ioo (-1 / 20 : ℝ) (11 / 20) := by
    simpa only [Z.pos_real] using (targetProfileOn_ne_zero (H := T.H) (z := Z.real t) |>.1 (by simpa [targetProfileOn, T.real_mem, Z.pos_real])).2
  refine (T.exists_isTestProfileCrossing.choose_spec δ d _ f T.B halfIntervalBump ((halfIntervalBump : ℝ → ℝ) - (Ioo (-1) 1).indicator fun _ => Q * δ) (-1 / 20) (by norm_num) rfl T.width
    (fun _ => ⟨halfIntervalBump.nonneg, halfIntervalBump.le_one⟩) (fun t n => Ioo_subset_Ioo_right (by linarith [Real.log_two_gt_d9]) (s t n)) (fun t t' k => ?_)
    (by rw [sub_sub_cancel]; exact i.1)).imp fun X p => p.mono (by rw [sub_sub_cancel, i.2]; nlinarith [d.1])
  rw [Pi.sub_apply, indicator_apply]; split_ifs with m
  · grw [← k]; linarith [le_of_abs_le (lip t t')]
  · rw [not_not.1 fun n => m (Ioo_subset_Ioo (by norm_num) (by norm_num) (s t n)), sub_self]; exact halfIntervalBump.nonneg

variable (x) in
structure Crossed (X : T.B.Crossing) : Prop where
  testProfileCrossing : T.Probes X (x⁻¹ ^ 50) (T.far x) (x⁻¹ ^ 49)
  deg_pos : 0 < X.deg
  le_len : x ^ 800 ≤ X.len
  ratio_le : X.ratio ≤ x ^ 101
  le_pow : ∀ p ∈ X.S, (p : ℝ) ≤ x ^ T.reach
  stepanov (N M : T.B.J) : Bdl N.1 → Bdl M.1 → rk (N ⊔ M) ≤ X.mean (X.span · N.1 M.1) + x⁻¹ ^ 48 + x⁻¹ ^ 800 * (ht N.1 + ht M.1)

theorem eventually_crossed [Linear Z] : ∀ᶠ x : ℝ in atTop, T.Crossed x (T.crossing x) := by
  obtain ⟨C, c, en⟩ := T.energy_stripOn
  have μ := T.B.pos
  have μ1 : mass T.B.ψ ≤ 1 := (mass_targetProfileOn _).2
  filter_upwards [T.eventually_isTestProfileCrossing, eventually_ge_atTop 3, eventually_ge_atTop ((102 * C + 4 * T.B.w + 3) / mass T.B.ψ)] with x h l k
  generalize T.crossing x = X at h
  rw [div_le_iff₀ μ] at k
  have w := X.w_pos
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have y1 := inv_le_one_of_one_le₀ x1
  have d : x⁻¹ ^ 50 ∈ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (by norm_num) (T.far_mem l).1
  have far := T.pow_le_exp_far x1
  have m : mass X.β = x⁻¹ ^ 100 / 2 := by rw [h.β_eq, T.mass_stripOn d.1.le]; ring
  have deg : Real.exp (T.far x) * (2 * T.B.w * x⁻¹) ≤ X.deg := by
    have a : x⁻¹ ^ 49 ≤ x⁻¹ := pow_le_of_le_one (by positivity) y1 (by norm_num)
    have b : (2 * T.B.w + 1) * x⁻¹ ≤ mass T.B.ψ := by rw [mul_inv_le_iff₀ x0]; linarith
    grw [show 2 * T.B.w * x⁻¹ ≤ mass T.B.ψ - x⁻¹ ^ 49 by linarith]; linarith [(abs_le.1 h.abs_deg_sub).1]
  refine ⟨h, deg.trans_lt' (by positivity), ?_, ?_, fun p n => ?_, fun N M a b => ?_⟩
  · rw [Crossing.len, X.jetCorank_eq_mass_div, m]; grw [← deg, ← far, pow_le_pow_right₀ x1 (by norm_num : 800 ≤ 899)]; apply le_of_eq; field_simp
  · rw [Crossing.ratio, m]; field_simp; linarith
  · have := (targetProfileOn_ne_zero.1 (h.ne_zero n d.1.le)).2.1
    rw [Z.pos_real, Target.far] at this
    rw [← Real.log_le_log_iff (Nat.cast_pos.2 p.2.pos) (by positivity), Real.log_pow]
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show 2 ≤ x by linarith)]
  obtain ⟨f, e⟩ := P.fin_of_energy_le (ψ := X.β) (x := 102 * C * x⁻¹ ^ 49 * (Real.exp (T.far x) * (x⁻¹ ^ 50 * x⁻¹ ^ 50 / 2))) (by positivity) <|
    h.β_eq ▸ (en _ d.1 _ _ d).trans <| ENNReal.ofReal_le_ofReal <| by
      grw [show 1 + Real.log (x⁻¹ ^ 50)⁻¹ ≤ 51 * x by rw [inv_pow, inv_inv, Real.log_pow]; push_cast; linarith [Real.log_le_self x0.le]]
      apply le_of_eq; field_simp; norm_num
  have s := h.stepanov d f a b
  have H := add_nonneg (Degrees.ht_nonneg a) (Degrees.ht_nonneg b)
  rw [← div_le_iff₀ (by positivity)] at e; rw [add_div] at s
  generalize ht N.1 + ht M.1 = t at s H
  have e₁ : T.B.w * t / (Real.exp (T.far x) * (x⁻¹ ^ 50 * x⁻¹ ^ 50 / 2)) ≤ mass T.B.ψ * (x⁻¹ ^ 800 * t) := by
    grw [← far, ← pow_le_pow_right₀ x1 (by norm_num : 901 ≤ 1000), show (T.B.w : ℝ) ≤ x * mass T.B.ψ / 2 by linarith]; apply le_of_eq; field_simp
  have e₂ : (102 * C + 3) * x⁻¹ ^ 49 ≤ mass T.B.ψ * x⁻¹ ^ 48 := by field_simp; linarith
  have e₃ : mass T.B.ψ * x⁻¹ ^ 50 ≤ x⁻¹ ^ 49 := by field_simp; linarith
  exact le_of_mul_le_mul_left (by linarith) μ

end FiniteCoverTheory.Cost.Target
