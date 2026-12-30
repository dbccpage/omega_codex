import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Set Filter
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate

lemma inv_norm_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : ℂ) (hr : y.re ≠ 0) (hi : y.im ≠ 0) :
    ‖y‖⁻¹ ≤ |y.re| ^ (-θ) * |y.im| ^ (-(1 - θ)) := by
  have ha : 0 < |y.re| := abs_pos.2 hr
  have hb : 0 < |y.im| := abs_pos.2 hi
  have hn : 0 < ‖y‖ := lt_of_lt_of_le ha (Complex.abs_re_le_norm y)
  have key : |y.re| ^ θ * |y.im| ^ (1 - θ) ≤ ‖y‖ := by
    calc |y.re| ^ θ * |y.im| ^ (1 - θ) ≤ ‖y‖ ^ θ * ‖y‖ ^ (1 - θ) := by
          gcongr
          · exact Complex.abs_re_le_norm y
          · exact Complex.abs_im_le_norm y
      _ = ‖y‖ := by rw [← Real.rpow_add hn]; simp
  have hp : 0 < |y.re| ^ θ * |y.im| ^ (1 - θ) := by positivity
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← mul_inv]
  exact inv_anti₀ hp key

lemma inv_min_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : ℂ) (hr : y.re ≠ 0) (hi : y.im ≠ 0) :
    (min 1 ‖y‖)⁻¹ ≤ 1 + |y.re| ^ (-θ) * |y.im| ^ (-(1 - θ)) := by
  have hn : 0 < ‖y‖ := lt_of_lt_of_le (abs_pos.2 hr) (Complex.abs_re_le_norm y)
  have hq : 0 ≤ |y.re| ^ (-θ) * |y.im| ^ (-(1 - θ)) := by positivity
  rcases le_total 1 ‖y‖ with h | h
  · rw [min_eq_left h, inv_one]; linarith
  · rw [min_eq_right h]; linarith [inv_norm_le h0 h1 y hr hi]

lemma sym_int {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (c D : ℝ) (hD : 0 ≤ D) :
    IntervalIntegrable (fun x => |x - c| ^ (-p)) volume (c - D) (c + D) ∧
      ∫ x in (c - D)..(c + D), |x - c| ^ (-p) = 2 * (D ^ (1 - p) / (1 - p)) := by
  have hr : -1 < -p := by linarith
  have h0 : IntervalIntegrable (fun u : ℝ => |u| ^ (-p)) volume 0 D := by
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr ?_
    intro u hu
    rw [uIoc_of_le hD] at hu
    simp [abs_of_pos hu.1]
  have h0' : IntervalIntegrable (fun u : ℝ => |u| ^ (-p)) volume (-D) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun u : ℝ => |u| ^ (-p)) (a := 0) (b := D)).1 h0
    simpa using this.symm
  have hI : ∫ u in (0 : ℝ)..D, |u| ^ (-p) = D ^ (1 - p) / (1 - p) := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => u ^ (-p)) (fun u hu => by
      rw [uIcc_of_le hD] at hu; simp [abs_of_nonneg hu.1])]
    rw [integral_rpow (Or.inl hr)]
    have : (0 : ℝ) ^ (-p + 1) = 0 := Real.zero_rpow (by linarith)
    rw [this, show -p + 1 = 1 - p by ring]; ring
  have hI' : ∫ u in (-D)..0, |u| ^ (-p) = D ^ (1 - p) / (1 - p) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := D) (fun u : ℝ => |u| ^ (-p))
    simp only [abs_neg, neg_zero] at this
    rw [← this, hI]
  have hsub : ∀ a b : ℝ, ∫ x in a..b, |x - c| ^ (-p) = ∫ u in (a - c)..(b - c), |u| ^ (-p) :=
    fun a b => intervalIntegral.integral_comp_sub_right (fun u : ℝ => |u| ^ (-p)) c
  constructor
  · have := (h0'.trans h0).comp_sub_right c
    convert this using 1 <;> ring
  · rw [hsub, show c - D - c = -D by ring, show c + D - c = D by ring,
      ← intervalIntegral.integral_add_adjacent_intervals h0' h0, hI', hI]; ring

lemma sub_int {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (c a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x => |x - c| ^ (-p)) volume a b ∧
      ∫ x in a..b, |x - c| ^ (-p) ≤ 2 * ((|a - c| + |b - c|) ^ (1 - p) / (1 - p)) := by
  set D := |a - c| + |b - c| with hD
  have D0 : 0 ≤ D := by positivity
  obtain ⟨hi, he⟩ := sym_int hp0 hp1 c D D0
  have h1 : c - D ≤ a := by
    have := neg_abs_le (a - c); have := abs_nonneg (b - c); linarith
  have h2 : b ≤ c + D := by
    have := le_abs_self (b - c); have := abs_nonneg (a - c); linarith
  have hsub : IntervalIntegrable (fun x => |x - c| ^ (-p)) volume a b :=
    hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc h1 h2)
  refine ⟨hsub, ?_⟩
  rw [← he]
  exact intervalIntegral.integral_mono_interval h1 hab h2
    (Eventually.of_forall fun x => by positivity) hi

lemma prod_le_sum_pow {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ a ∈ s, 0 ≤ g a) :
    ∏ a ∈ s, g a ≤ 1 + ∑ a ∈ s, g a ^ s.card := by
  have hs : 0 ≤ ∑ a ∈ s, g a ^ s.card := Finset.sum_nonneg fun a ha => pow_nonneg (hg a ha) _
  by_cases h : ∀ a ∈ s, g a ≤ 1
  · have := Finset.prod_le_one₀ hg h
    linarith
  · push Not at h
    obtain ⟨a₀, ha₀, h1⟩ := h
    have hne : s.Nonempty := ⟨a₀, ha₀⟩
    obtain ⟨a₁, ha₁, he⟩ := Finset.exists_mem_eq_sup' hne g
    have hle : ∀ a ∈ s, g a ≤ g a₁ := fun a ha => he ▸ Finset.le_sup' g ha
    calc ∏ a ∈ s, g a ≤ ∏ _a ∈ s, g a₁ := Finset.prod_le_prod₀ hg hle
      _ = g a₁ ^ s.card := Finset.prod_const _
      _ ≤ ∑ a ∈ s, g a ^ s.card :=
          Finset.single_le_sum (f := fun a => g a ^ s.card) (fun a ha => pow_nonneg (hg a ha) _) ha₁
      _ ≤ _ := by linarith

lemma one_add_add_pow_le_three_pow_mul (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u + v) ^ n ≤ 3 ^ n * (1 + u ^ n + v ^ n) := by
  obtain ⟨M, hMe⟩ : ∃ M, M = max 1 (max u v) := ⟨_, rfl⟩
  have hM : 1 + u + v ≤ 3 * M := by
    have := le_max_left 1 (max u v); have := le_max_left u v; have := le_max_right u v
    have := le_max_right 1 (max u v); rw [hMe]; linarith
  have hMn : M ^ n ≤ 1 + u ^ n + v ^ n := by
    have h1 : 0 ≤ u ^ n := pow_nonneg hu n
    have h2 : 0 ≤ v ^ n := pow_nonneg hv n
    rw [hMe]
    rcases max_choice 1 (max u v) with h | h <;> rw [h]
    · simp; linarith
    · rcases max_choice u v with h' | h' <;> rw [h'] <;> linarith
  calc (1 + u + v) ^ n ≤ (3 * M) ^ n := pow_le_pow_left₀ (by positivity) hM n
    _ = 3 ^ n * M ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hMn (by positivity)


lemma pi_prod_int {J : Type*} [Fintype J] (I : J → Set ℝ) (f : J → ℝ → ℝ)
    (hf : ∀ a, IntegrableOn (f a) (I a)) :
    IntegrableOn (fun t : J → ℝ => ∏ a, f a (t a)) (Set.univ.pi I) ∧
      ∫ t in Set.univ.pi I, ∏ a, f a (t a) = ∏ a, ∫ x in I a, f a x := by
  have e : (volume : Measure (J → ℝ)).restrict (Set.univ.pi I) =
      Measure.pi (fun a => (volume : Measure ℝ).restrict (I a)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, e]
    exact Integrable.fintype_prod (f := f) (μ := fun a => (volume : Measure ℝ).restrict (I a)) hf
  · rw [e]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun a => f a)

lemma t_fac {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (L e : ℝ) (hL : 0 ≤ L) (I : Set ℝ)
    (hI : I ⊆ Set.Icc (-L) L) (hm : MeasurableSet I) :
    IntegrableOn (fun t => 1 + |t - e| ^ (-p)) I ∧
      ∫ t in I, (1 + |t - e| ^ (-p)) ≤ 2 * L + 2 * ((|-L - e| + |L - e|) ^ (1 - p) / (1 - p)) := by
  obtain ⟨hi, hb⟩ := sub_int hp0 hp1 e (-L) L (by linarith)
  have hi1 : IntervalIntegrable (fun t => 1 + |t - e| ^ (-p)) volume (-L) L :=
    intervalIntegrable_const.add hi
  have hIcc : IntegrableOn (fun t => 1 + |t - e| ^ (-p)) (Set.Icc (-L) L) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hi1
  refine ⟨hIcc.mono_set hI, ?_⟩
  calc ∫ t in I, (1 + |t - e| ^ (-p)) ≤ ∫ t in Set.Icc (-L) L, (1 + |t - e| ^ (-p)) :=
        setIntegral_mono_set hIcc (Eventually.of_forall fun t => by positivity) hI.eventuallyLE
    _ = ∫ t in (-L)..L, (1 + |t - e| ^ (-p)) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    _ = 2 * L + ∫ t in (-L)..L, |t - e| ^ (-p) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hi]; simp; ring
    _ ≤ _ := by linarith

def SingularPowerMajorant (n : ℕ) (θ : ℝ) {J : Type*} (s : Finset J) (c1 c2 : J → ℝ) (x : ℝ) : ℝ :=
  1 + ∑ j ∈ s, 3 ^ n * (1 + |x - c1 j| ^ (-(θ * n)) + |x - c2 j| ^ (-(θ * n)))

lemma singularPowerMajorant_nonneg (n : ℕ) (θ : ℝ) {J : Type*} (s : Finset J) (c1 c2 : J → ℝ) (x : ℝ) :
    0 ≤ SingularPowerMajorant n θ s c1 c2 x := by
  unfold SingularPowerMajorant; positivity

lemma prod_le_singularPowerMajorant {θ : ℝ} (hθ : 0 ≤ θ) {J : Type*} (s : Finset J) (c1 c2 : J → ℝ) (x : ℝ) :
    ∏ j ∈ s, (1 + |x - c1 j| ^ (-θ) + |x - c2 j| ^ (-θ)) ≤ SingularPowerMajorant s.card θ s c1 c2 x := by
  refine (prod_le_sum_pow s _ (fun j _ => by positivity)).trans ?_
  unfold SingularPowerMajorant
  gcongr with j hj
  refine (one_add_add_pow_le_three_pow_mul _ (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast (|x - c1 j| ^ (-θ)), ← Real.rpow_natCast (|x - c2 j| ^ (-θ)),
    ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
  ring_nf

lemma integral_Gx_bound {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hn : θ * n < 1) {J : Type*} (s : Finset J) (c1 c2 : J → ℝ)
    (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (SingularPowerMajorant n θ s c1 c2) volume a b ∧
      ∫ x in a..b, SingularPowerMajorant n θ s c1 c2 x ≤ (b - a) + ∑ j ∈ s, 3 ^ n * ((b - a) +
        2 * ((|a - c1 j| + |b - c1 j|) ^ (1 - θ * n) / (1 - θ * n)) +
        2 * ((|a - c2 j| + |b - c2 j|) ^ (1 - θ * n) / (1 - θ * n))) := by
  have h0 : 0 ≤ θ * n := by positivity
  have hI : ∀ j, IntervalIntegrable (fun x => 3 ^ n * (1 + |x - c1 j| ^ (-(θ * n)) + |x - c2 j| ^ (-(θ * n))))
      volume a b := fun j =>
    ((intervalIntegrable_const.add (sub_int h0 hn (c1 j) a b hab).1).add (sub_int h0 hn (c2 j) a b hab).1).const_mul _
  have hS : IntervalIntegrable (fun x => ∑ j ∈ s, 3 ^ n * (1 + |x - c1 j| ^ (-(θ * n)) + |x - c2 j| ^ (-(θ * n))))
      volume a b := by
    rw [← Finset.sum_fn]; exact IntervalIntegrable.sum s fun j _ => hI j
  have hG : IntervalIntegrable (SingularPowerMajorant n θ s c1 c2) volume a b := intervalIntegrable_const.add hS
  refine ⟨hG, ?_⟩
  unfold SingularPowerMajorant
  rw [intervalIntegral.integral_add intervalIntegrable_const hS, intervalIntegral.integral_finsetSum fun j _ => hI j]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  gcongr with j hj
  rw [intervalIntegral.integral_const_mul]
  gcongr
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (sub_int h0 hn (c1 j) a b hab).1)
    (sub_int h0 hn (c2 j) a b hab).1, intervalIntegral.integral_add intervalIntegrable_const
    (sub_int h0 hn (c1 j) a b hab).1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith [(sub_int h0 hn (c1 j) a b hab).2, (sub_int h0 hn (c2 j) a b hab).2]

lemma gauss_small (A : ℝ) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, x ^ A * Real.exp (-(x ^ 2) / 4) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A (1 / 4) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max 1 x₀, le_max_left _ _, fun x hx => ?_⟩
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx
  have := hx₀ x ((le_max_right _ _).trans hx)
  refine le_trans ?_ this.le
  gcongr
  nlinarith

end ArtinGaloisProofs.HorizontalEndsEstimate
