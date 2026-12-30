import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BallMass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

noncomputable section
namespace FormsAsCovers.Summit.Exact.Theta
open Real MeasureTheory Grand.Entry FormsAsCovers.Infinity
open FormsAsCovers.Infinity.Pole (Tempered bell bell_pos bell_le_one smear lattice_sum)
open scoped SchwartzMap
variable {M N a b : ℝ} {f d : ℂ → ℝ}

def weight (a τ : ℝ) (t : Atom 1) : ℝ := bell (exp (-a) / exp τ * ‖(t 0 : ℂ)‖)

def heap (f : ℂ → ℝ) (a τ : ℝ) : ℝ := ∑' t : Atom 1, weight a τ t * smear f (t 0) (exp τ : ℝ)

structure Balanced (M : ℝ) (f : ℂ → ℝ) : Prop extends Tempered M f where
  zero : f 0 = 0
  mean : ∫ v, f v = 0

theorem exists_blur : ∃ C ≥ 0, ∀ {M f}, Balanced M f → ∀ v, ∀ s > (0 : ℝ), |smear f v s - f v| ≤ C * M * min s 1 / (1 + ‖v‖) ^ 3 := by
  obtain ⟨C, pC, k⟩ := Pole.exists_smear
  refine ⟨C + 1, by positivity, fun {M f} h v s ps => ?_⟩
  replace k := k h.1 v s; have := h.nonneg
  rw [Complex.norm_of_nonneg ps.le] at k
  obtain l | l := le_total s 1
  · rw [min_eq_left l]; exact (k.1 l).trans (by gcongr <;> simp)
  grw [abs_sub, k.2 l h.mean, h.le, min_eq_right l, mul_one, add_one_mul, add_div, div_div]
  gcongr _ / ?_ + _ / ?_
  · exact le_trans (b := (s * (1 + ‖v‖ / s)) ^ 3) (by gcongr; grw [mul_one_add, mul_div_cancel₀ _ ps.ne', ← l])
      (by rw [mul_pow]; gcongr; exacts [le_add_of_nonneg_right (by positivity), by simp])
  exact pow_le_pow_right₀ (by simp) (by simp)

theorem summable_weight {u : Atom 1 → ℝ} (h : ∀ t, |u t| ≤ M) (a τ) : Summable fun t => weight a τ t * u t := by
  obtain ⟨B, pB, decay⟩ := Pole.exists_bell_le
  have := (abs_nonneg _).trans (h 0)
  refine (lattice_sum (a := exp (-a) / exp τ) (B := B * M) (by positivity) fun t => ?_).1
  grw [abs_mul, h, weight, abs_of_pos (bell_pos _), decay _ (by positivity), div_mul_eq_mul_div B]
  gcongr; exacts [le_add_of_nonneg_right (by positivity), by simp]

theorem Balanced.hasSum (h : Balanced M f) (a τ) : HasSum (fun t : Atom 1 => weight a τ t * smear f (t 0) (exp τ : ℝ)) (heap f a τ) := by
  obtain ⟨C, pC, k⟩ := exists_blur
  have := h.nonneg
  exact (summable_weight (M := C * M * min (exp τ) 1 + M) (fun t => (congrArg abs (sub_add_cancel _ (f (t 0)))).ge.trans <|
    norm_add_le_of_le (E := ℝ) ((k h _ _ (exp_pos τ)).trans (div_le_self (by positivity) (one_le_pow₀ (by simp)))) (h.abs_le _)) a τ).hasSum

theorem Balanced.heap_add (h : Balanced M f) (k : Balanced N d) (a τ) : heap (f + d) a τ = heap f a τ + heap d a τ := by
  have int {M f} (h : Balanced M f) (v p) : Integrable fun ζ : ℂ => bell ‖ζ‖ * f (v + ζ * p) :=
    have := h.continuous
    (Integrable.of_integral_ne_zero ((GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos).trans_ne (by simp))).mul_bdd (c := M) (by fun_prop) (.of_forall fun _ => h.abs_le _)
  exact (((h.hasSum a τ).add (k.hasSum a τ)).congr_fun fun t => by simp only [Pole.smear, Pi.add_apply, mul_add, integral_add (int h ..) (int k ..)]).tsum_eq

theorem exists_heap_le : ∃ C ≥ 0, ∀ {M f}, Balanced M f → ∀ a ≥ 0, ∀ τ, |heap f a τ| ≤ C * M * (exp (a / 2) * exp (-|τ| / 2)) := by
  obtain ⟨C, pC, mass⟩ := Pole.exists_mass
  refine ⟨4 * C + 32, by positivity, fun {M f} h a pa τ => ?_⟩
  have pM := h.nonneg
  replace mass := mass h.1 h.zero h.mean (g := 1) (m := 1) (exp_pos (-a)) (exp_pos τ) (Complex.norm_of_nonneg (exp_nonneg τ)) (by simpa)
  simp only [one_mul, div_one, one_pow, inv_one] at mass
  have less {x y} (k : |heap f a τ| ≤ C * (M * (1 + 1)) * exp x) (le : x ≤ y) : |heap f a τ| ≤ (4 * C + 32) * M * exp y := k.trans (by gcongr ?_ * exp ?_; nlinarith)
  rw [← exp_add]
  obtain l | l := le_total 0 τ
  · exact less (Real.exp_neg τ ▸ mass.1 (one_le_exp l)) (by rw [abs_of_nonneg l]; linarith)
  rw [abs_of_nonpos l]
  obtain k | k := le_or_gt τ (-a)
  · exact less (exp_sub τ (-a) ▸ mass.2.1 (exp_le_exp.2 k)) (by linarith)
  have sum := (lattice_sum (u := fun t => f (t 0)) (B := M) one_pos fun t => (h.le _).trans (by rw [one_mul]; gcongr <;> simp)).2
  refine (congrArg abs (sub_add_cancel ..)).ge.trans ((norm_add_le_of_le (E := ℝ) (mass.2.2 (exp_lt_exp.2 k) (exp_le_one_iff.2 l)) sum).trans ?_)
  grw [(div_le_one (exp_pos _)).2 (exp_le_exp.2 k.le), exp_le_one_iff.2 l, ← one_le_exp (by linarith)]; apply le_of_eq; ring

theorem weight_sub (le : a ≤ b) (near : b - a ≤ 2⁻¹) (τ t) : weight b τ t - weight a τ t ∈ Set.Icc 0 (16 * (b - a) * (exp (-a / 2) * exp (-τ / 2) * √‖(t 0 : ℂ)‖)) := by
  obtain ⟨u, pu, eu⟩ : ∃ u ≥ 0, u = exp (-b / 2) * exp (-τ / 2) * √‖(t 0 : ℂ)‖ := ⟨_, by positivity, rfl⟩
  have eq c : weight c τ t = exp (-(π * u ^ 4) * exp (2 * (b - c))) := congrArg exp <| by
    rw [eu, mul_pow _ (√_), pow_mul (√_) 2 2, sq_sqrt (norm_nonneg _), ← exp_sub, ← exp_add, mul_pow, ← exp_nat_mul, ← exp_nat_mul,
      show (2 : ℕ) * (-c - τ) = (4 : ℕ) * (-b / 2 + -τ / 2) + 2 * (b - c) by push_cast; ring, exp_add]; ring
  have pδ := sub_nonneg.2 le
  have top : exp (2 * (b - a)) - 1 ≤ 4 * (b - a) := (le_of_abs_le (abs_exp_sub_one_le (abs_le.2 ⟨by linarith, by linarith⟩))).trans_eq (by rw [abs_of_nonneg (by positivity)]; ring)
  have small : exp (-(π * u ^ 4)) * (π * u ^ 4) ≤ 4 * u := (le_total u 1).elim
    (fun l => by grw [exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), pi_le_four, pow_le_of_le_one pu l four_ne_zero, one_mul])
    fun l => le_trans (b := 1) (by rw [Real.exp_neg, inv_mul_le_one₀ (exp_pos _)]; linarith [add_one_le_exp (π * u ^ 4)]) (by linarith)
  rw [eq, eq, sub_self, mul_zero, exp_zero, mul_one]
  refine ⟨sub_nonneg.2 (exp_le_exp.2 (mul_le_of_one_le_right (neg_nonpos.2 (by positivity)) (one_le_exp (by positivity)))), ?_⟩
  calc _ = exp (-(π * u ^ 4)) * (1 - exp (-(π * u ^ 4 * (exp (2 * (b - a)) - 1)))) := by rw [mul_one_sub, ← exp_add]; ring_nf
    _ ≤ exp (-(π * u ^ 4)) * (π * u ^ 4 * (4 * (b - a))) := by grw [← add_one_le_exp (-(_ * (_ - 1))), ← top]; linarith
    _ ≤ _ := by grw [← mul_assoc, small, eu, show -b ≤ -a by linarith]; linarith

theorem hasTotal_weight {t : Atom 1} (ne : (t 0 : ℂ) ≠ 0) (a b) : HasTotal (fun τ => weight b τ t - weight a τ t) 0 (b - a) := by
  obtain ⟨B, pB, decay⟩ := Pole.exists_bell_le
  obtain ⟨T, h⟩ := exists_hasTotal (g := fun τ => 1 - bell (exp (-τ))) (a := 1) (K := B) (K' := π) (by unfold bell; fun_prop)
    (fun τ _ => by
      grw [sub_sub_cancel_left, abs_neg, abs_of_pos (bell_pos _), decay _ (exp_nonneg _), ← le_self_pow₀ (le_add_of_nonneg_right (exp_nonneg _)) (by simp),
        ← le_add_of_nonneg_left (a := exp (-τ)) zero_le_one, Real.exp_neg, div_inv_eq_mul])
    fun τ _ => by simpa [bell] using Patch.bell_sub_le 0 (exp (-τ))
  have eq c τ : weight c τ t = bell (exp (-((τ - (log ‖(t 0 : ℂ)‖ - c)) / 1))) := by
    rw [weight, show -((τ - (log ‖(t 0 : ℂ)‖ - c)) / 1) = -c - τ + log ‖(t 0 : ℂ)‖ by ring, exp_add, exp_sub, exp_log (norm_pos_iff.2 ne)]
  exact ((h.comp one_pos (log ‖(t 0 : ℂ)‖ - a)).sub (h.comp one_pos (log ‖(t 0 : ℂ)‖ - b))).congr (fun τ => by rw [eq, eq]; ring) (by simp) (by ring)

theorem hasTotal_main (h : Balanced M f) (ne : ∑' t : Atom 1, f (t 0) ≠ 0) (le : a ≤ b) :
    HasTotal (fun τ => ∑' t, (weight b τ t - weight a τ t) * f (t 0)) 0 ((b - a) * ∑' t : Atom 1, f (t 0)) := by
  obtain rfl | lt := le.eq_or_lt
  · exact ⟨by simp, by simp⟩
  have sum := of_not_not (mt tsum_eq_zero_of_not_summable ne)
  have each (f : ℂ → ℝ) (z : f 0 = 0) (t) : Integrable (fun τ => (weight b τ t - weight a τ t) * f (t 0)) ∧ ∫ τ, (weight b τ t - weight a τ t) * f (t 0) = (b - a) * f (t 0) := by
    by_cases e : (t 0 : ℂ) = 0
    · simp only [e, z]; simp
    obtain ⟨i, k⟩ := hasTotal_weight e a b
    simp only [zero_mul, sub_zero] at i k
    exact ⟨i.mul_const _, by rw [integral_mul_const, k]⟩
  have : Countable GaussianInt := Function.Injective.countable (f := fun t : GaussianInt => (t.re, t.im)) fun _ _ => by simp [Zsqrtd.ext_iff]
  have e := integral_tsum_of_summable_integral_norm (each f h.zero · |>.1) ((sum.abs.mul_left (b - a)).congr fun t => by
    rw [← (each (|f ·|) (by simp [h.zero]) t).2]; congr with τ
    rw [norm_mul, norm_of_nonneg (sub_nonneg.2 (by simp only [weight, bell, neg_mul]; gcongr))]; rfl)
  simp only [fun t => (each f h.zero t).2, tsum_mul_left] at e
  exact e ▸ hasTotal_integral (.of_integral_ne_zero (e ▸ mul_ne_zero (sub_pos.2 lt).ne' ne))

theorem summable_root : Summable fun t : Atom 1 => √‖(t 0 : ℂ)‖ / (1 + ‖(t 0 : ℂ)‖) ^ 3 := by
  refine ((EisensteinSeries.summable_one_div_norm_rpow (k := 5 / 2) (by norm_num)).comp_injective (i := fun t : Atom 1 => ![(t 0).re, (t 0).im])
    fun a b e => by simpa [funext_iff, Zsqrtd.ext_iff] using e).of_nonneg_of_le (fun _ => by positivity) fun t => ?_
  obtain z | ne := eq_or_ne (t 0) 0
  · exact le_of_eq_of_le (by simp [z]) (rpow_nonneg (norm_nonneg _) _)
  have pos : 0 < ‖(t 0 : ℂ)‖ := by simpa
  refine le_trans (b := ‖(t 0 : ℂ)‖ ^ (-(5 / 2) : ℝ)) ?_ (rpow_le_rpow_of_nonpos (norm_pos_iff.2 (by simpa [Zsqrtd.ext_iff] using ne)) ((pi_norm_le_iff_of_nonneg pos.le).2
    (Fin.forall_fin_two.2 ⟨by simpa [Int.norm_eq_abs] using Complex.abs_re_le_norm (t 0), by simpa [Int.norm_eq_abs] using Complex.abs_im_le_norm (t 0)⟩)) (by norm_num))
  grw [← le_add_of_nonneg_left (a := ‖(t 0 : ℂ)‖) zero_le_one, sqrt_eq_rpow, ← rpow_sub_natCast pos.ne']; norm_num

theorem exists_change : ∃ C ≥ 0, ∀ {M N f d a b G G'}, Balanced M f → Balanced N d → ∑' t : Atom 1, f (t 0) ≠ 0 → 0 ≤ a → a ≤ b → b - a ≤ 2⁻¹ → HasTotal (heap f a) 0 G →
    HasTotal (heap (f + d) b) 0 G' → (b - a) * ∑' t : Atom 1, f (t 0) ≤ G' - G + C * (M * (b - a) * exp (-a / 2) + N * exp (b / 2)) := by
  obtain ⟨⟨A, pA, blur⟩, ⟨B, pB, crude⟩, S, sum⟩ := And.intro exists_blur (And.intro exists_heap_le summable_root)
  obtain ⟨C, c₁, c₂⟩ := exists_ge_ge B (16 * A * S)
  refine ⟨4 * C, by linarith, fun {M N f d a b G G'} h k ne pa le near x y => ?_⟩
  have := h.nonneg; have := k.nonneg; have := sub_nonneg.2 le
  refine ((hasTotal_main h ne le).le_peak (K := C * (M * (b - a) * exp (-a / 2) + N * exp (b / 2))) (τ := 0) ((y.sub x).congr (fun _ => rfl) (sub_self 0) rfl) two_pos fun τ => ?_).trans_eq (by ring)
  have peak : exp (-τ / 2) * min (exp τ) 1 = exp (-|τ| / 2) := by
    obtain l | l := le_total 0 τ
    · rw [min_eq_right (one_le_exp l), abs_of_nonneg l, mul_one]
    rw [min_eq_left (exp_le_one_iff.2 l), abs_of_nonpos l, ← exp_add]; ring_nf
  have error := (((h.hasSum b τ).sub (h.hasSum a τ)).sub (((summable_weight (fun t => h.abs_le (t 0)) b τ).sub (summable_weight (fun t => h.abs_le (t 0)) a τ)).congr
    fun _ => (sub_mul ..).symm).hasSum).norm_le_of_bounded (sum.mul_left (16 * A * (M * (b - a) * exp (-a / 2) * exp (-|τ| / 2)))) fun t => by
      rw [← sub_mul, ← mul_sub, ← peak]
      exact (norm_mul_le_of_le ((abs_of_nonneg (weight_sub le near τ t).1).trans_le (weight_sub le near τ t).2) (blur h _ _ (exp_pos τ))).trans_eq (by ring)
  rw [h.heap_add k, sub_zero]
  linarith [(abs_le.1 error).1, (abs_le.1 (crude k b (pa.trans le) τ)).1, mul_le_mul_of_nonneg_right c₁ (show 0 ≤ N * exp (b / 2) * exp (-|τ| / 2) by positivity),
    mul_le_mul_of_nonneg_right c₂ (show 0 ≤ M * (b - a) * exp (-a / 2) * exp (-|τ| / 2) by positivity)]

theorem exp_le_nine (h : a ≤ 2) : exp a ≤ 9 := by grw [h, ← one_add_one_eq_two, exp_add, ← sq, exp_one_lt_three]; norm_num

theorem eventually_tempered (F : 𝓢(ℂ, ℝ)) : ∀ᶠ M in Filter.atTop, ∀ r, |r| ≤ 2 → Tempered M fun v => F (exp r • v) := by
  obtain ⟨N, h⟩ : ∃ N, Tempered N F := ⟨_, Pole.tempered_of F .id fun j l x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 1)) le_rfl l F x⟩
  have := h.nonneg
  filter_upwards [Filter.eventually_ge_atTop (9 ^ 8 * N), Filter.eventually_ge_atTop (9 ^ 9 * N)] with M a b r le
  have up (v : ℂ) : ‖exp r • v‖ ≤ 9 * ‖v‖ := by grw [norm_smul_of_nonneg (exp_nonneg r), exp_le_nine (le_of_abs_le le)]
  have low (v : ℂ) : (1 + ‖v‖) / 9 ≤ 1 + ‖exp r • v‖ := by
    grw [norm_smul_of_nonneg (exp_nonneg r), ← inv_le_of_inv_le₀ (exp_pos r) (Real.exp_neg r ▸ exp_le_nine ((neg_le_abs r).trans le))]; linarith
  refine ⟨a.trans' (by positivity), by fun_prop, fun v => by grw [h.le, ← low, ← a]; apply le_of_eq; field_simp, fun v w => ?_⟩
  grw [smul_add, h.sub, ← low v, show 1 + ‖exp r • w‖ ≤ 9 * (1 + ‖w‖) by linarith [up w], up, ← b]; apply le_of_eq; field_simp

theorem exists_dilate (F : 𝓢(ℂ, ℝ)) (zero : F 0 = 0) (mean : ∫ v, F v = 0) : ∃ M ≥ 0, ∀ r, |r| ≤ 2 → Balanced M (fun v => F (exp r • v)) ∧
    ∀ s, |s| ≤ 2 → Balanced (M * |s - r|) fun v => F (exp s • v) - F (exp r • v) := by
  obtain ⟨E, e⟩ : ∃ E : 𝓢(ℂ, ℝ), ∀ v, E v = fderiv ℝ F v v :=
    ⟨SchwartzMap.bilinLeftCLM (.id ℝ (ℂ →L[ℝ] ℝ)) (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth (SchwartzMap.fderivCLM ℝ ℂ ℝ F), fun _ => rfl⟩
  have deriv (v : ℂ) r : HasDerivAt (fun r => F (exp r • v)) (E (exp r • v)) r := e _ ▸ F.differentiableAt.hasFDerivAt.comp_hasDerivAt r ((Real.hasDerivAt_exp r).smul_const v)
  have null r : ∫ v, F (exp r • v) = 0 := by rw [Measure.integral_comp_smul, mean, smul_zero]
  obtain ⟨M, pM, x, y⟩ := ((Filter.eventually_ge_atTop 0).and ((eventually_tempered F).and (eventually_tempered E))).exists
  refine ⟨M, pM, fun r a => ⟨⟨x r a, by simpa, null r⟩, fun s b => ?_⟩⟩
  have step {g g' : ℝ → ℝ} {C} (h : ∀ r, HasDerivAt g (g' r) r) (le : ∀ r, |r| ≤ 2 → |g' r| ≤ C) : |g s - g r| ≤ C * |s - r| :=
    (convex_Icc (-2) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ => (h r).hasDerivWithinAt) (fun r m => le r (abs_le.2 m)) (abs_le.1 a) (abs_le.1 b)
  exact ⟨⟨by positivity, by fun_prop, fun v => (step (deriv v) fun r a => (y r a).le v).trans_eq (by ring), fun v w => (congrArg abs (sub_sub_sub_comm ..)).trans_le
    ((step (fun r => (deriv (v + w) r).fun_sub (deriv v r)) fun r a => (y r a).sub v w).trans_eq (by ring))⟩, by simp,
    by rw [integral_sub (F.integrable.comp_smul (exp_ne_zero s)) (F.integrable.comp_smul (exp_ne_zero r)), null, null, sub_self]⟩

theorem exists_lipschitz (F : 𝓢(ℂ, ℝ)) (zero : F 0 = 0) (mean : ∫ v, F v = 0) {c} (pc : 0 < c) (low : ∀ r, |r| ≤ 2 → c ≤ ∑' t : Atom 1, F (exp r • t 0)) :
    ∀ᶠ C in Filter.atTop, ∀ {r s a b G G'}, |r| ≤ 2 → |s| ≤ 2 → C ≤ a → C ≤ b → |b - a| ≤ 2⁻¹ → HasTotal (heap (fun v => F (exp r • v)) a) 0 G →
      HasTotal (heap (fun v => F (exp s • v)) b) 0 G' → |b - a| ≤ C * (|G' - G| + |s - r| * exp (max a b / 2)) := by
  obtain ⟨⟨A, pA, change⟩, M, pM, dilate⟩ := And.intro exists_change (exists_dilate F zero mean)
  filter_upwards [Filter.eventually_ge_atTop (2 / c), Filter.eventually_ge_atTop (2 * A * M / c), Filter.eventually_forall_ge_atTop.2
    (((tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.atTop_div_const two_pos)).const_mul (A * M)).eventually_le_const (u := c / 2) (by simpa))]
    with C c₁ c₂ small r s a b G G' hr hs ha hb near x y
  wlog le : a ≤ b generalizing r s a b G G'
  · rw [abs_sub_comm b, abs_sub_comm G', abs_sub_comm s, max_comm]; exact this hs hr hb ha (abs_sub_comm b a ▸ near) y x (le_of_not_ge le)
  have pδ := sub_nonneg.2 le
  have key := change (dilate r hr).1 ((dilate r hr).2 s hs) (pc.trans_le (low r hr)).ne' (le_trans (by positivity) (c₁.trans ha)) le (le_of_abs_le near) x (G' := G')
    (by simpa only [Pi.add_def, add_sub_cancel] using y)
  have tiny : A * M * exp (-a / 2) ≤ c / 2 := neg_div (2 : ℝ) a ▸ small a ha
  rw [abs_of_nonneg pδ, max_eq_right le, mul_add]
  nth_grw 1 [← c₁]; grw [← c₂]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (low r hr) pδ, mul_le_mul_of_nonneg_left tiny pδ, le_abs_self (G' - G)]

end FormsAsCovers.Summit.Exact.Theta
