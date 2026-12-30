import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NumeratorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places

def RealComplexPower (Y : ℝ) (w : ℂ) : ℂ := exp ((Real.log Y : ℂ) * w)

lemma norm_realComplexPower (Y : ℝ) (w : ℂ) : ‖RealComplexPower Y w‖ = Real.exp (Real.log Y * w.re) := by
  simp [RealComplexPower, Complex.norm_exp]

lemma continuous_realComplexPower (Y : ℝ) : Continuous (RealComplexPower Y) := by unfold RealComplexPower; fun_prop

def Kern (g : ℂ → ℂ) : Prop := Differentiable ℂ g ∧ g 0 = 1 ∧ (∀ α : ℂ, 0 < α.re → kk α = g α / α) ∧
  ∀ (n : ℕ) (b : ℝ), ∃ K, 0 < K ∧ ∀ w : ℂ, |w.re| ≤ b → ‖g w‖ * (1 + ‖w‖) ^ n ≤ K

lemma kern_ex (h : LabelledConfigurationBounds.CutInt) : ∃ g, Kern g := by
  obtain ⟨-, g, h1, h2, h3, h4⟩ := h
  refine ⟨g, h1, h2, h3, fun n b => ?_⟩
  obtain ⟨K, hK⟩ := h4 n b
  refine ⟨max K 1, by positivity, fun w hw => le_trans ?_ (le_max_left K 1)⟩
  have h := hK w hw
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv] at h
  exact (le_div_iff₀ (by positivity)).1 h

lemma sq_le_one_add (w : ℂ) : 1 + w.im ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
  nlinarith [Complex.abs_im_le_norm w, abs_nonneg w.im, sq_abs w.im, norm_nonneg w]

lemma Kern.quad {g : ℂ → ℂ} (hg : Kern g) (n : ℕ) (b : ℝ) :
    ∃ K, 0 < K ∧ ∀ w : ℂ, |w.re| ≤ b → ‖g w‖ * (1 + ‖w‖) ^ n ≤ K / (1 + w.im ^ 2) := by
  obtain ⟨K, hK, h⟩ := hg.2.2.2 (n + 2) b
  refine ⟨K, hK, fun w hw => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h' := h w hw
  rw [pow_add, ← mul_assoc] at h'
  exact (mul_le_mul_of_nonneg_left (sq_le_one_add w) (by positivity)).trans h'

lemma line_bound {f : ℝ → ℂ} {A : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2)) : Integrable f ∧ ‖∫ t, f t‖ ≤ A * Real.pi := by
  have hi : Integrable fun t : ℝ => A / (1 + t ^ 2) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
  refine ⟨hi.mono' hf (Eventually.of_forall h), (norm_integral_le_of_norm_le hi (Eventually.of_forall h)).trans (le_of_eq ?_)⟩
  simp only [div_eq_mul_inv]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma line_re (s t : ℝ) : ((s : ℂ) + t * I).re = s ∧ ((s : ℂ) + t * I).im = t := by simp

lemma cutE_eq_integral (hC : LabelledConfigurationBounds.CutInt) (hM : MeanValueSeriesProperties.Mono) {g : ℂ → ℂ} (hg : Kern g) {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (l : B.P → ℂ) (Y σ : ℝ) (hY : 0 < Y) (hσ : 0 < σ) (hs : Summable fun p => ‖sh l σ p‖) :
    A6.lengthTruncatedExponential l Y = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, RealComplexPower Y (σ + t * I) * (g (σ + t * I) / (σ + t * I)) *
      exp (∑' p, sh l (σ + t * I) p) := by
  obtain ⟨hp, hfin, -, hlen, hsh, -, -, hex⟩ := hM B.toPlaces hB
  have hpos : ∀ p : B.P, (0 : ℝ) < nm p := fun p => by
    have := (hp p).2.2.2; exact_mod_cast (by omega : 0 < nm p)
  have hnorm : ∀ (p : B.P) (t : ℝ), ‖sh l (σ + t * I) p‖ = ‖sh l σ p‖ := fun p t => by
    simp only [sh, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (hpos p)]
    simp
  have hmn : ∀ (μ : B.P →₀ ℕ) (t : ℝ), ‖mono (sh l (σ + t * I)) μ‖ = ‖mono (sh l σ) μ‖ := fun μ t => by
    simp only [mono, Finsupp.prod, norm_prod, norm_pow, hnorm]
  set u : ℝ → ℂ := fun t => RealComplexPower Y (σ + t * I) * (g (σ + t * I) / (σ + t * I)) with hu
  obtain ⟨K, hK, hb⟩ := hg.quad 0 σ
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hcg := hg.1.continuous
  have hcu : Continuous u := by
    apply Continuous.mul ((continuous_realComplexPower Y).comp (by fun_prop))
    exact Continuous.div (hcg.comp (by fun_prop)) (by fun_prop) hne
  have hub : ∀ t, ‖u t‖ ≤ (Real.exp (Real.log Y * σ) * K / σ) / (1 + t ^ 2) := fun t => by
    have h1 := hb (σ + t * I) (by simp [abs_of_pos hσ])
    rw [pow_zero, mul_one, (line_re σ t).2] at h1
    have h2 : σ ≤ ‖(σ : ℂ) + t * I‖ := by simpa using Complex.re_le_norm ((σ : ℂ) + t * I)
    rw [hu]; simp only [norm_mul, norm_div, norm_realComplexPower, (line_re σ t).1]
    calc _ ≤ Real.exp (Real.log Y * σ) * ((K / (1 + t ^ 2)) / σ) := by gcongr
      _ = _ := by ring
  have hui : Integrable u := (line_bound hcu.aestronglyMeasurable hub).1
  set F : (B.P →₀ ℕ) → ℝ → ℂ := fun μ t => u t * (mono (sh l (σ + t * I)) μ / fact μ) with hF
  have hFn : ∀ μ t, ‖F μ t‖ = ‖u t‖ * (‖mono (sh l σ) μ‖ / fact μ) := fun μ t => by
    simp [hF, norm_mul, norm_div, hmn, Complex.norm_natCast]
  have hFc : ∀ μ, Continuous (F μ) := fun μ => by
    apply hcu.mul (Continuous.div_const _ _)
    simp only [mono, Finsupp.prod]
    refine continuous_finset_prod _ fun p _ => Continuous.pow ?_ _
    simp only [sh]
    refine continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))
    exact_mod_cast (ne_of_gt (by exact_mod_cast hpos p : 0 < nm p))
  have hFi : ∀ μ, Integrable (F μ) := fun μ =>
    (hui.norm.mul_const _).mono' (hFc μ).aestronglyMeasurable (Eventually.of_forall fun t => (hFn μ t).le)
  have hsum : Summable fun μ => ∫ t, ‖F μ t‖ := by
    simp only [hFn, integral_mul_const]
    exact (hex (sh l σ) hs).2.summable.mul_left _
  have key : ∀ μ : B.P →₀ ℕ, (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ
      = (2 * Real.pi : ℂ)⁻¹ * ∫ t, F μ t := fun μ => by
    have hl : (0 : ℝ) < len μ := by
      have := (hlen μ μ).2.1; exact_mod_cast this
    have e := hC.1 (Y / len μ) σ (div_pos hY hl) hσ
    rw [← Real.log_inv, inv_div] at e
    rw [e, mul_assoc, mul_div_assoc, ← integral_mul_const, ← integral_div]
    congr 1; apply integral_congr_ae; filter_upwards with t
    simp only [hF, hu, hsh μ l]
    rw [hg.2.2.1 _ (by simp [hσ])]
    have hl' : ((len μ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hYl : ((Y / len μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hY hl).ne'
    rw [Complex.cpow_def_of_ne_zero hYl, Complex.cpow_def_of_ne_zero hl', ← Complex.ofReal_log (div_pos hY hl).le,
      ← Complex.natCast_log, Real.log_div hY.ne' hl.ne', RealComplexPower]
    push_cast
    rw [sub_mul, Complex.exp_sub, mul_neg, Complex.exp_neg]
    ring
  have hsupp : (Function.support fun μ : B.P →₀ ℕ => (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ).Finite := by
    refine (hfin (Y * Real.exp 1)).2.subset fun μ hμ => ?_
    by_contra hc
    simp only [Set.mem_setOf_eq, not_le] at hc
    apply hμ
    have : η₀ (Real.log (len μ / Y)) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : Real.exp 1 < len μ / Y := by rw [lt_div_iff₀ hY]; linarith
      have := Real.log_lt_log (Real.exp_pos 1) this
      rw [Real.log_exp] at this; linarith
    simp [this]
  rw [A6.lengthTruncatedExponential, ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsupp]
  simp only [key]
  haveI : Countable (B.P →₀ ℕ) := by
    rw [← Set.countable_univ_iff]
    exact (Set.countable_iUnion fun n : ℕ => (hfin n).2.countable).mono fun μ _ => Set.mem_iUnion.2 ⟨len μ, le_rfl (a := ((len μ : ℕ) : ℝ))⟩
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hFi hsum]
  congr 1; apply integral_congr_ae; filter_upwards with t
  simp only [hF]
  rw [tsum_mul_left, (hex (sh l (σ + t * I)) (by simpa only [hnorm] using hs)).1.tsum_eq]

lemma shift_one (hV : A6.VShift) {g : ℂ → ℂ} (hg : Kern g) (Y a σ : ℝ) (p : ℂ) (H : ℂ → ℂ)
    (ha : a < p.re) (hσ : p.re < σ) (hH : AnalyticOnNhd ℂ H {z | a ≤ z.re ∧ z.re ≤ σ})
    (hb : ∃ (R K₀ : ℝ) (P : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → R ≤ |z.im| → ‖H z‖ ≤ K₀ * (1 + ‖z‖) ^ P) :
    Integrable (fun t : ℝ => RealComplexPower Y (a + t * I) * g (a + t * I) * H (a + t * I) / (a + t * I - p)) ∧
    Integrable (fun t : ℝ => RealComplexPower Y (σ + t * I) * g (σ + t * I) * H (σ + t * I) / (σ + t * I - p)) ∧
    ∫ t : ℝ, RealComplexPower Y (σ + t * I) * g (σ + t * I) * H (σ + t * I) / (σ + t * I - p) =
      (∫ t : ℝ, RealComplexPower Y (a + t * I) * g (a + t * I) * H (a + t * I) / (a + t * I - p)) +
        2 * Real.pi * (RealComplexPower Y p * g p * H p) := by
  obtain ⟨R, K₀, P, hb⟩ := hb
  obtain ⟨Kg, hKg, hgb⟩ := hg.quad P (max |a| |σ|)
  set F : ℂ → ℂ := fun z => RealComplexPower Y z * g z * H z with hF
  have hFa : AnalyticOnNhd ℂ F {z | a ≤ z.re ∧ z.re ≤ σ} := fun z hz =>
    (((show Differentiable ℂ (RealComplexPower Y) by unfold RealComplexPower; fun_prop).analyticAt z).mul (hg.1.analyticAt z)).mul (hH z hz)
  set E := max (Real.exp (Real.log Y * a)) (Real.exp (Real.log Y * σ))
  obtain ⟨M, hM⟩ := (((isCompact_Icc (a := a) (b := σ)).reProdIm (isCompact_Icc (a := -|R|) (b := |R|))).exists_bound_of_continuousOn
    (hFa.continuousOn.mono fun z hz => ⟨(Complex.mem_reProdIm.1 hz).1.1, (Complex.mem_reProdIm.1 hz).1.2⟩))
  set Kc := max (E * (max K₀ 0 * Kg)) (max M 0 * (1 + R ^ 2)) with hKc
  have hFb : ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → ‖F z‖ ≤ Kc / (1 + z.im ^ 2) := fun z h1 h2 => by
    by_cases hR : R ≤ |z.im|
    · have he : ‖RealComplexPower Y z‖ ≤ E := by
        rw [norm_realComplexPower]
        rcases le_total 0 (Real.log Y) with h | h
        · exact le_max_of_le_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 h))
        · exact le_max_of_le_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h1 h))
      have hg' := hgb z (abs_le_max_abs_abs h1 h2)
      have hH' : ‖H z‖ ≤ max K₀ 0 * (1 + ‖z‖) ^ P := (hb z h1 h2 hR).trans (by gcongr; exact le_max_left _ _)
      have hd : 0 < 1 + z.im ^ 2 := by positivity
      calc ‖F z‖ = ‖RealComplexPower Y z‖ * (‖g z‖ * ‖H z‖) := by simp [hF, norm_mul, mul_assoc]
        _ ≤ E * (‖g z‖ * (max K₀ 0 * (1 + ‖z‖) ^ P)) := by gcongr
        _ = E * (max K₀ 0 * (‖g z‖ * (1 + ‖z‖) ^ P)) := by ring
        _ ≤ E * (max K₀ 0 * (Kg / (1 + z.im ^ 2))) := by gcongr
        _ = E * (max K₀ 0 * Kg) / (1 + z.im ^ 2) := by ring
        _ ≤ Kc / (1 + z.im ^ 2) := by gcongr; exact le_max_left _ _
    · have hz : |z.im| ≤ |R| := le_trans (le_of_lt (not_le.1 hR)) (le_abs_self R)
      have hm := hM z (Complex.mem_reProdIm.2 ⟨⟨h1, h2⟩, abs_le.1 hz⟩)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul (hm.trans (le_max_left _ _)) (by linarith [sq_le_sq.2 hz]) (by positivity) (le_max_right _ _)
  set m := min 1 (min (p.re - a) (σ - p.re))
  have hm : 0 < m := by simp [m]; constructor <;> linarith
  have hK0 : 0 ≤ Kc := le_max_of_le_right (by positivity)
  have hw : ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → (1 ≤ |z.im - p.im| ∨ z.re = a ∨ z.re = σ) →
      ‖F z / (z - p)‖ ≤ (Kc / m) / (1 + z.im ^ 2) := fun z h1 h2 h3 => by
    have hd : m ≤ ‖z - p‖ := by
      rcases h3 with h | h | h
      · exact (min_le_left _ _).trans (h.trans (by simpa using Complex.abs_im_le_norm (z - p)))
      · refine le_trans ?_ (Complex.abs_re_le_norm (z - p))
        rw [Complex.sub_re, h, abs_of_neg (by linarith)]
        linarith [min_le_right (1 : ℝ) (min (p.re - a) (σ - p.re)), min_le_left (p.re - a) (σ - p.re)]
      · refine le_trans ?_ (Complex.abs_re_le_norm (z - p))
        rw [Complex.sub_re, h, abs_of_pos (by linarith)]
        linarith [min_le_right (1 : ℝ) (min (p.re - a) (σ - p.re)), min_le_right (p.re - a) (σ - p.re)]
    rw [norm_div]
    calc _ ≤ (Kc / (1 + z.im ^ 2)) / m := by gcongr; exact hFb z h1 h2
      _ = _ := by ring
  have hint : ∀ s : ℝ, (s = a ∨ s = σ) → Integrable (fun t : ℝ => F (s + t * I) / (s + t * I - p)) := fun s hs => by
    have hs1 : a ≤ s ∧ s ≤ σ := by rcases hs with rfl | rfl <;> constructor <;> linarith
    refine (line_bound (A := Kc / m) (Continuous.aestronglyMeasurable ?_) fun t => ?_).1
    · apply Continuous.div
      · exact hFa.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using hs1
      · fun_prop
      · intro t h
        have := congrArg Complex.re h; simp at this
        rcases hs with rfl | rfl <;> linarith
    · simpa using hw (s + t * I) (by simp [hs1.1]) (by simp [hs1.2]) (Or.inr (by simpa using hs))
  refine ⟨hint a (Or.inl rfl), hint σ (Or.inr rfl), ?_⟩
  refine hV F a σ p (F p) (fun t => (Kc / m) / (1 + t ^ 2)) ha hσ hFa ?_ ?_ hw rfl
  · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (Kc / m)
  · refine Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_left _ _ ?_)
    have : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    simpa [Real.norm_eq_abs, sq_abs, Function.comp_def] using (tendsto_pow_atTop (two_ne_zero)).comp this

lemma shift_two (hV : A6.VShift) {g : ℂ → ℂ} (hg : Kern g) (Y a σ : ℝ) (w₀ r : ℂ) (G : ℂ → ℂ)
    (ha : a < 0) (hσ : 0 < σ) (ha' : a < w₀.re) (hσ' : w₀.re < σ) (hr : r ≠ 0 → w₀ ≠ 0)
    (hG : AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ σ})
    (hb : ∃ (R K₀ : ℝ) (P : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → R ≤ |z.im| → ‖G z‖ ≤ K₀ * (1 + ‖z‖) ^ P) :
    let f : ℝ → ℝ → ℂ := fun s t => RealComplexPower Y (s + t * I) * (g (s + t * I) / (s + t * I)) * (G (s + t * I) + r / (s + t * I - w₀))
    ∫ t : ℝ, f σ t = (∫ t : ℝ, f a t) + 2 * Real.pi * (G 0 + r * (RealComplexPower Y w₀ * g w₀ - 1) / w₀) := by
  intro f
  have h1 : ∃ (R K₀ : ℝ) (P : ℕ), ∀ z : ℂ, a ≤ z.re → z.re ≤ σ → R ≤ |z.im| → ‖(fun _ : ℂ => (1 : ℂ)) z‖ ≤ K₀ * (1 + ‖z‖) ^ P :=
    ⟨0, 1, 0, fun z _ _ _ => by simp⟩
  obtain ⟨A1, B1, E1⟩ := shift_one hV hg Y a σ 0 G (by simpa) (by simpa) hG hb
  obtain ⟨A2, B2, E2⟩ := shift_one hV hg Y a σ w₀ (fun _ => 1) ha' hσ' analyticOnNhd_const h1
  obtain ⟨A3, B3, E3⟩ := shift_one hV hg Y a σ 0 (fun _ => 1) (by simpa) (by simpa) analyticOnNhd_const h1
  have hsplit : ∀ s : ℝ, s ≠ 0 → s ≠ w₀.re → f s = fun t : ℝ => RealComplexPower Y (s + t * I) * g (s + t * I) * G (s + t * I) / (s + t * I - 0) +
      ((r / w₀) * (RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - w₀)) -
       (r / w₀) * (RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - 0))) := fun s h0 hw => by
    funext t
    have hw1 : (s : ℂ) + t * I ≠ 0 := fun h => h0 (by simpa using congrArg Complex.re h)
    have hw2 : (s : ℂ) + t * I - w₀ ≠ 0 := fun h => hw (by linarith [show s - w₀.re = 0 by simpa using congrArg Complex.re h])
    simp only [f, sub_zero]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp; ring
    · have := hr hr0; field_simp; ring
  have hi : ∀ s : ℝ, s ≠ 0 → s ≠ w₀.re →
      Integrable (fun t : ℝ => RealComplexPower Y (s + t * I) * g (s + t * I) * G (s + t * I) / (s + t * I - 0)) →
      Integrable (fun t : ℝ => RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - w₀)) →
      Integrable (fun t : ℝ => RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - 0)) →
      ∫ t, f s t = (∫ t : ℝ, RealComplexPower Y (s + t * I) * g (s + t * I) * G (s + t * I) / (s + t * I - 0)) +
      ((r / w₀) * (∫ t : ℝ, RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - w₀)) -
       (r / w₀) * (∫ t : ℝ, RealComplexPower Y (s + t * I) * g (s + t * I) * 1 / (s + t * I - 0))) := fun s h0 hw i1 i2 i3 => by
    rw [hsplit s h0 hw]
    refine (integral_add i1 ((i2.const_mul (r / w₀)).sub (i3.const_mul (r / w₀)))).trans ?_
    congr 1
    refine (integral_sub (i2.const_mul (r / w₀)) (i3.const_mul (r / w₀))).trans ?_
    rw [integral_const_mul, integral_const_mul]
  rw [hi σ hσ.ne' hσ'.ne' B1 B2 B3, hi a ha.ne ha'.ne A1 A2 A3, E1, E2, E3]
  simp [RealComplexPower, hg.2.1]; ring

def cap (A u : ℝ) : ℝ := 2 * A / (A + |u| * (1 + |u|))

lemma min_le_cap {A q u : ℝ} (hA : 0 < A) (hq : 0 < q) (hu : |u| ≤ q) : min 1 (A / (q * (1 + q))) ≤ cap A u := by
  have hQ : |u| * (1 + |u|) ≤ q * (1 + q) := by gcongr
  have hQ0 : 0 < q * (1 + q) := by positivity
  have hd : 0 < A + |u| * (1 + |u|) := by positivity
  rw [cap]
  rcases le_or_gt A (q * (1 + q)) with h | h
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hQ0 hd]; nlinarith
  · refine (min_le_left _ _).trans ?_
    rw [one_le_div hd]; linarith

lemma cap_int {A : ℝ} (hA : 0 < A) : Continuous (cap A) ∧ (∀ u, 0 ≤ cap A u) ∧ Integrable (cap A) ∧
    ∫ u, cap A u ≤ A * (4 * Real.log (1 + 1 / A) + 4 * Real.pi) := by
  have hc : Continuous (cap A) := by
    unfold cap
    exact Continuous.div continuous_const (by fun_prop) fun u => by positivity
  have h0 : ∀ u, 0 ≤ cap A u := fun u => by unfold cap; positivity
  have hk : Continuous fun u : ℝ => (A + |u|)⁻¹ := by
    exact Continuous.inv₀ (by fun_prop) fun u => by positivity
  set f : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator fun u => 2 * A * (A + |u|)⁻¹ with hf
  have hfi : Integrable f := (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_const.mul hk).integrableOn_Icc)
  have hgi : Integrable fun u : ℝ => 4 * A * (1 + u ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
  have hle : ∀ u, cap A u ≤ f u + 4 * A * (1 + u ^ 2)⁻¹ := fun u => by
    by_cases hu : |u| ≤ 1
    · rw [hf, Set.indicator_of_mem (by simpa [abs_le] using hu)]
      have : (0:ℝ) ≤ 4 * A * (1 + u ^ 2)⁻¹ := by positivity
      have : cap A u ≤ 2 * A * (A + |u|)⁻¹ := by
        rw [cap, div_eq_mul_inv]; gcongr; nlinarith [abs_nonneg u]
      linarith
    · rw [hf, Set.indicator_of_notMem (by simpa [abs_le] using hu), zero_add, cap, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_abs u, abs_nonneg u, not_le.1 hu]
  have hi : Integrable (cap A) := (hfi.add hgi).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hle u)
  refine ⟨hc, h0, hi, (integral_mono hi (hfi.add hgi) hle).trans ?_⟩
  have e1 : ∫ u in (0:ℝ)..1, (A + |u|)⁻¹ = Real.log (1 + 1 / A) := by
    rw [intervalIntegral.integral_congr (g := fun u => (A + u)⁻¹) (fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu; simp [abs_of_nonneg hu.1]),
      intervalIntegral.integral_comp_add_left (fun u => u⁻¹) A, add_zero, integral_inv_of_pos hA (by linarith)]
    congr 1; field_simp
  have e2 : ∫ u in (-1:ℝ)..0, (A + |u|)⁻¹ = Real.log (1 + 1 / A) := by
    rw [← e1]
    simpa using (intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 0) fun u => (A + |u|)⁻¹)
  have e3 : ∫ u, f u = 2 * A * (2 * Real.log (1 + 1 / A)) := by
    rw [hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable (-1) 0) (hk.intervalIntegrable 0 1), e1, e2]
    ring
  rw [integral_add' hfi hgi, e3, integral_const_mul, integral_univ_inv_one_add_sq]
  linarith

end ArtinGaloisProofs.NumeratorFactorBound
