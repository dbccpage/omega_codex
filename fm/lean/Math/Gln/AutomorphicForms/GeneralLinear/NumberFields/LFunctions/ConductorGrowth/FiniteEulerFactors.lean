import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.EulerProducts

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Growth.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem norm_multiset_map_prod₂ (l : Multiset ℂ) (f : ℂ → ℂ) : ‖(l.map f).prod‖ = (l.map fun z => ‖f z‖).prod := by
  induction l using Multiset.induction_on <;> simp [*]

theorem mle {X : Type} (l : Multiset X) {f g : X → ℝ} {K : ℝ} (h : ∀ z ∈ l, 0 ≤ f z ∧ f z ≤ K * g z) : 0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ K ^ l.card * (l.map g).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    obtain ⟨h3, h4⟩ := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact ⟨mul_nonneg h3 h1, (mul_le_mul h4 h2 h1 (h3.trans h4)).trans_eq (by ring)⟩

theorem volume_union_le_card_mul {X : Type} (l : Multiset X) {p : X → Set ℝ} {η : ℝ} (η0 : 0 ≤ η) (h : ∀ z, volume (p z) ≤ .ofReal η) {D : ℕ} (c : l.card ≤ D) :
    volume {t | ∃ z ∈ l, t ∈ p z} ≤ .ofReal (D * η) := by
  refine ((measure_mono ?_).trans (measure_biUnion_finset_le l.toFinset p)).trans ((Finset.sum_le_sum fun z _ => h z).trans ?_)
  · exact fun t ⟨z, hz, ht⟩ => Set.mem_biUnion (Multiset.mem_toFinset.2 hz) ht
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => η0, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact l.toFinset_card_le.trans c

def PP (l : Multiset ℂ) (j : ℕ) (y : ℝ) : ℝ := (l.map fun z => ∏ r ∈ Finset.Icc 1 j, ‖1 / 2 - (r : ℕ) + y * I + z‖).prod

theorem iter {L : ℂ → ℂ} {C Q : ℂ} {l : Multiset ℂ} (d : Differentiable ℂ L) (ne : ∀ s : ℂ, 2 < s.re → L s ≠ 0)
    (h : ∀ s, C * L (s - 2) * conj (L (conj (1 - s))) = Q ^ 2 * (l.map fun z => (s - 1 + z) * (s - 2 + z)).prod * L s * conj (L (conj (3 - s)))) (i : ℕ) (y : ℝ) :
    ‖C‖ ^ i * ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖ = ‖Q‖ ^ (2 * i) * PP l (2 * i) y * ‖L (1 / 2 + (2 * i : ℕ) + y * I)‖ := by
  have c := d.continuous
  have fr : ∃ᶠ t : ℝ in 𝓝 y, L (1 / 2 + t * I) ≠ 0 := fun z => by
    have t : Tendsto (fun t : ℝ => (1 / 2 + t * I : ℂ)) (𝓝[≠] y) (𝓝[≠] (1 / 2 + y * I)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
    exact ne 3 (by norm_num) ((analyticOnNhd_univ_iff_differentiable.2 d).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
      (t.frequently ((z.filter_mono nhdsWithin_le_nhds).mono fun _ => not_not.1).frequently) trivial)
  have cp : Continuous (PP l (2 * i)) := continuous_multiset_prod _ fun z _ => by fun_prop
  refine (fr.mono fun t ht => ?_).mem_of_closed (isClosed_eq (f := fun y : ℝ => ‖C‖ ^ i * ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖)
    (g := fun y : ℝ => ‖Q‖ ^ (2 * i) * PP l (2 * i) y * ‖L (1 / 2 + (2 * i : ℕ) + y * I)‖) (by fun_prop) (by fun_prop))
  clear cp
  induction i with
  | zero => simp [PP]
  | succ i ih =>
    have n : ‖L (1 / 2 + (2 * i : ℕ) + t * I)‖ ≠ 0 := norm_ne_zero_iff.2 (by
      rcases i with _ | i
      · simpa using ht
      · exact ne _ (by have : (0 : ℝ) ≤ i := i.cast_nonneg; simp; linarith))
    have e := congrArg norm (h (1 / 2 - (2 * i : ℕ) + t * I))
    have p : PP l (2 * (i + 1)) t = PP l (2 * i) t * ‖(l.map fun z => (1 / 2 - (2 * i : ℕ) + t * I - 1 + z) * (1 / 2 - (2 * i : ℕ) + t * I - 2 + z)).prod‖ := by
      rw [norm_multiset_map_prod₂, PP, PP, ← Multiset.prod_map_mul]
      refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
      rw [mul_add, mul_one, Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), norm_mul, mul_assoc]
      congr 3 <;> push_cast <;> ring
    rw [show conj (1 - (1 / 2 - (2 * i : ℕ) + t * I) : ℂ) = 1 / 2 + (2 * i : ℕ) + t * I by apply Complex.ext <;> simp; ring,
      show conj (3 - (1 / 2 - (2 * i : ℕ) + t * I) : ℂ) = 1 / 2 + (2 * (i + 1) : ℕ) + t * I by apply Complex.ext <;> simp; ring] at e
    simp only [norm_mul, norm_pow, norm_conj] at e
    simp only [Set.mem_ofPred_eq] at ih ⊢
    rw [p, show (1 / 2 - (2 * (i + 1) : ℕ) + t * I : ℂ) = 1 / 2 - (2 * i : ℕ) + t * I - 2 by push_cast; ring]
    refine mul_right_cancel₀ n ?_
    generalize ‖((l.map _).prod : ℂ)‖ = x at e
    linear_combination ‖C‖ ^ i * e + ‖Q‖ ^ 2 * x * ‖L (1 / 2 + (2 * (i + 1) : ℕ) + t * I)‖ * ih

theorem arch (D j : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ K ≥ (1 : ℝ), ∀ (l : Multiset ℂ) (y : ℝ), l.card = D → 0 ≤ PP l j y ∧ PP l j y ≤ K * (l.map fun z => 1 + ‖z + y * I‖).prod ^ j ∧
    ((∀ z ∈ l, δ ≤ |y + z.im|) → (l.map fun z => 1 + ‖z + y * I‖).prod ^ j ≤ K * PP l j y) := by
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have d0 : 0 ≤ (1 + j) / δ := by positivity
  refine ⟨((1 + j + (1 + j) / δ) ^ j) ^ D, one_le_pow₀ (one_le_pow₀ (by linarith)), fun l y c => ?_⟩
  have n (r) (hr : r ∈ Finset.Icc 1 j) : ‖(1 / 2 - (r : ℕ) : ℂ)‖ ≤ j := by
    have h1 : (1 : ℝ) ≤ r := mod_cast (Finset.mem_Icc.1 hr).1
    have h2 : (r : ℝ) ≤ j := mod_cast (Finset.mem_Icc.1 hr).2
    rw [show (1 / 2 - r : ℂ) = (1 / 2 - r : ℝ) by push_cast; rfl, norm_real]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e (x : ℝ) : x ^ j = ∏ _ ∈ Finset.Icc 1 j, x := by simp
  rw [← and_assoc, ← Multiset.prod_map_pow, ← c]
  refine ⟨mle l fun z _ => ⟨by positivity, ?_⟩, fun h => (mle l fun z hz => ⟨by positivity, ?_⟩).2⟩
  · rw [← mul_pow, e]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r hr => ?_
    rw [add_assoc, add_comm _ z]
    nlinarith [norm_add_le (1 / 2 - r : ℂ) (z + y * I), n r hr, norm_nonneg (z + y * I)]
  · rw [e, e, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r hr => ?_
    have h1 : δ ≤ ‖1 / 2 - (r : ℕ) + y * I + z‖ := (h z hz).trans (le_of_eq_of_le (by simp) (abs_im_le_norm _))
    have h2 := norm_sub_le (1 / 2 - (r : ℕ) + y * I + z) (1 / 2 - (r : ℕ))
    rw [show 1 / 2 - (r : ℕ) + y * I + z - (1 / 2 - (r : ℕ)) = z + y * I by ring] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 d0
    rw [div_mul_cancel₀ _ δ0.ne'] at h3
    nlinarith [n r hr]

variable {k : Type} [Field k] [NumberField k]

theorem q_pos (v : Pl k) : 0 < q v := by linarith [(numberFieldPlaces_residueCard_holds k).1 v]
theorem norm_qs_eq_rpow_neg_re (v : Pl k) (s : ℂ) : ‖qs v s‖ = q v ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos (q_pos v) _
theorem residueCpow_eq_exp_log (v : Pl k) (s : ℂ) : qs v s = exp (Real.log (q v) * -s) := by
  rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 (q_pos v).ne'), ofReal_log (q_pos v).le]

theorem circ (v : Pl k) {η : ℝ} (η0 : 0 < η) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (x w : ℂ) (y : ℝ), volume {t ∈ Set.Icc y (y + 1) | ‖1 - w * qs v (x + t * I)‖ < δ} ≤ .ofReal η := by
  have l0 : Real.log (q v) ≠ 0 := (Real.log_pos (by linarith [(numberFieldPlaces_residueCard_holds k).1 v])).ne'
  have c : Continuous fun u : ℝ => ‖1 - qs v (u * I)‖ := by simp only [residueCpow_eq_exp_log]; fun_prop
  have t := tendsto_measure_biInter_gt (μ := volume) (s := fun δ : ℝ => Set.Icc (-1 : ℝ) 1 ∩ {u | ‖1 - qs v (u * I)‖ ≤ 4 * δ}) (a := 0)
    (fun δ _ => (measurableSet_Icc.inter (isClosed_le c continuous_const).measurableSet).nullMeasurableSet)
    (fun i j _ h u hu => ⟨hu.1, hu.2.out.trans (by linarith)⟩) ⟨1, one_pos, ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne⟩
  rw [measure_mono_null (t := Set.range fun n : ℤ => -(n * (2 * Real.pi) / Real.log (q v))) (fun u hu => ?_) ((Set.countable_range _).measure_zero _)] at t
  · filter_upwards [t.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 η0)), nhdsWithin_le_nhds (eventually_lt_nhds one_half_pos)] with δ h d x w y
    obtain e | ⟨t₀, h0, h1⟩ := Set.eq_empty_or_nonempty {t ∈ Set.Icc y (y + 1) | ‖1 - w * qs v (x + t * I)‖ < δ}
    · rw [e, measure_empty]; exact zero_le
    rw [Function.comp_apply, ← measure_preimage_add_right _ (-t₀)] at h
    refine le_trans (measure_mono ?_) h
    refine fun t ⟨g0, g1⟩ => ⟨⟨by linarith [g0.1, h0.2], by linarith [g0.2, h0.1]⟩, ?_⟩
    rw [show qs v (x + t * I) = qs v (x + t₀ * I) * qs v ((t + -t₀ : ℝ) * I) by simp only [residueCpow_eq_exp_log, ← Complex.exp_add]; congr 1; push_cast; ring, ← mul_assoc] at g1
    simp only [Set.mem_ofPred_eq]
    generalize w * qs v _ = a at h1 g1
    generalize qs v _ = b at g1
    have e1 := norm_sub_le (1 - a * b) (1 - a)
    have e2 := norm_add_le (1 - a) a
    rw [show 1 - a * b - (1 - a) = a * (1 - b) by ring, norm_mul] at e1
    rw [sub_add_cancel, norm_one] at e2
    nlinarith [norm_nonneg (1 - b), d]
  · have : ‖1 - qs v (u * I)‖ ≤ 0 := le_of_forall_pos_le_add fun δ d => by linarith [(Set.mem_iInter₂.1 hu (δ / 4) (by positivity)).2.out]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 ((residueCpow_eq_exp_log _ _).symm.trans (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm)
    have := congrArg im hn
    simp only [mul_neg, neg_im, ← mul_assoc, mul_I_im, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, re_ofNat, im_ofNat, mul_zero, sub_zero] at this
    exact ⟨n, by field_simp; linarith⟩

theorem fin (S : Finset (Pl k)) (M : ℕ) (x : ℂ) {δ : ℝ} (δ0 : 0 < δ) : ∃ K ≥ (1 : ℝ), ∀ (β : Sys k) (t : ℝ), (∀ v, (β v).card ≤ M ∧ ∀ z ∈ β v, ‖z‖ ^ 2 < q v) →
    ‖∏ v ∈ S, eulerFactorPolynomial (β v) (qs v (x + t * I))‖ ≤ K ∧ ((∀ v ∈ S, ∀ z ∈ β v, δ ≤ ‖1 - z * qs v (x + t * I)‖) → 1 ≤ K * ‖∏ v ∈ S, eulerFactorPolynomial (β v) (qs v (x + t * I))‖) := by
  have p (v : Pl k) : 0 < q v * q v ^ (-x.re) := mul_pos (q_pos v) (Real.rpow_pos_of_pos (q_pos v) _)
  have i := inv_pos.2 δ0
  have o (v : Pl k) : 1 ≤ 1 + q v * q v ^ (-x.re) + δ⁻¹ := by linarith [p v]
  refine ⟨∏ v ∈ S, (1 + q v * q v ^ (-x.re) + δ⁻¹) ^ M, Finset.one_le_prod₀ fun v _ => one_le_pow₀ (o v), fun β t h => ⟨?_, fun g => ?_⟩⟩
  · rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    rw [eulerFactorPolynomial, norm_multiset_map_prod₂]
    refine (mle (g := fun _ => 1) _ fun z hz => ⟨norm_nonneg _, (norm_sub_le _ _).trans ?_⟩).2.trans (by simpa using pow_le_pow_right₀ (o v) (h v).1)
    have : ‖z‖ ≤ q v := by nlinarith [(h v).2 z hz, (numberFieldPlaces_residueCard_holds k).1 v]
    rw [norm_mul, norm_qs_eq_rpow_neg_re, norm_one, mul_one, show (x + t * I).re = x.re by simp]
    linarith [mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos (q_pos v) (-x.re)).le]
  · rw [norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.one_le_prod₀ fun v hv => le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (o v) (h v).1) (norm_nonneg _))
    rw [eulerFactorPolynomial, norm_multiset_map_prod₂]
    refine le_of_eq_of_le (by simp) (mle (f := fun _ => 1) _ fun z hz => ⟨zero_le_one, ?_⟩).2
    exact (inv_mul_cancel₀ δ0.ne').ge.trans (mul_le_mul (by linarith [p v]) (g v hv z hz) δ0.le (by linarith [o v]))

end GeneralLinearForms.Growth.A
