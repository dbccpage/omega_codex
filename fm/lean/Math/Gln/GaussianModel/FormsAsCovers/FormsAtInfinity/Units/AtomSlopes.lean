import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Atom

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real

variable {n K : ℕ} {p q : Vec n} {φ β : Vec n → ℝ} {R : ℝ}

theorem len_nonneg (q : Vec n) : 0 ≤ len q := sqrt_nonneg _

theorem len_sq (q : Vec n) : len q ^ 2 = ∑ i, ‖q i‖ ^ 2 := sq_sqrt (by positivity)

theorem len_eq (q : Vec n) : len q = ‖WithLp.toLp 2 q‖ := (EuclideanSpace.norm_eq _).symm

theorem len_smul (c : ℂ) (q : Vec n) : len (c • q) = ‖c‖ * len q := by rw [len_eq, len_eq, WithLp.toLp_smul, norm_smul]

theorem norm_le_len (q : Vec n) : ‖q‖ ≤ len q := (pi_norm_le_iff_of_nonneg (len_nonneg q)).2 fun i => len_eq q ▸ PiLp.norm_apply_le (WithLp.toLp 2 q) i

theorem len_le_norm (q : Vec n) : len q ≤ (n + 1) * ‖q‖ := sqrt_le_iff.2 ⟨by positivity, by
  grw [norm_le_pi_norm q]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow]; gcongr; nlinarith [n.cast_nonneg (α := ℝ)]⟩

theorem len_pos (h : q ≠ 0) : 0 < len q := (norm_pos_iff.2 h).trans_le (norm_le_len q)

theorem norm_mem (h : len q = 1) (l : n + 1 ≤ R) : ‖q‖ ∈ Icc R⁻¹ R := by
  have := n.cast_nonneg (α := ℝ)
  exact ⟨(inv_le_iff_one_le_mul₀' (by linarith)).2 ((h.ge.trans (len_le_norm q)).trans (by gcongr)), by linarith [norm_le_len q]⟩

theorem exists_slope (h : Regular p 8 φ) (hp : len p = 1) (v) : ∃ (ℓ : Vec n × Vec n →L[ℝ] ℝ), HasFDerivAt (fun z : Vec n × Vec n => pole φ z.1 z.2) ℓ (v, p) ∧
    ∃ C ≥ 0, ∀ e q, len q = 1 → |pole φ (e + v) q - pole φ v p - ℓ (e, q - p)| ≤ C * (‖e‖ ^ 2 + ‖q - p‖ ^ 2) := by
  obtain ⟨C, j⟩ := jet_pole (R := n + 2) h (by rintro rfl; simp [len] at hp) (by positivity)
  obtain ⟨c, ℓ, z, -, b⟩ := j v (Y := {z : Vec n × Vec n // ‖z.2‖ ∈ Icc (n + 2 : ℝ)⁻¹ (n + 2)}) (·.1) (·.2)
  have b (z hz) := (b ⟨z, hz⟩).2
  dsimp only at b
  obtain rfl : pole φ v p = c := by simpa only [sub_self, map_zero, norm_zero, sq, mul_zero, sub_zero, abs_nonpos_iff, sub_eq_zero] using b (v, p) (norm_mem hp (by simp))
  refine ⟨ℓ, .of_isLittleO ((Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub (v, p) one_lt_two)), C, (abs_nonneg _).trans z, fun e q l => ?_⟩
  · have m := norm_mem hp le_rfl
    filter_upwards [(continuous_snd.norm.tendsto (v, p)).eventually (Icc_mem_nhds (a := (n + 2 : ℝ)⁻¹) (b := n + 2) (lt_of_lt_of_le (by gcongr; simp) m.1) (m.2.trans_lt (by simp)))] with z hz
    simpa using b z hz
  · have := b (e + v, q) (norm_mem l (by simp))
    rw [Prod.mk_sub_mk, add_sub_cancel_right] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans z))
    rw [Prod.norm_mk]; obtain e | e := max_choice ‖e‖ ‖q - p‖ <;> simp [e]

theorem sliced_le (h : Bump φ) (ne : p ≠ 0) : ∃ C, ∀ v τ, ‖sliced φ v p τ‖ ≤ C * exp (-|τ| / 1) := by
  obtain ⟨C, c, a⟩ := blur_early h
  obtain ⟨D, d, b⟩ := abs_blur_le_div_norm_sq h
  refine ⟨C * ‖p‖ + D / ‖p‖ ^ 2, fun v τ => ?_⟩
  rw [sliced, add_mul, div_one]; split_ifs with l
  · refine le_add_of_le_of_nonneg ((a _ _).trans_eq ?_) (by positivity)
    simp [norm_smul, abs_of_nonpos l]; ring
  · have l := not_le.1 l; have := norm_pos_iff.2 ne
    rw [sub_zero]; refine le_add_of_nonneg_of_le (by positivity) ((b _ _ (smul_ne_zero (exp_pos _).ne' ne)).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_exp, abs_of_pos l, exp_neg, ← div_eq_mul_inv, div_div, mul_pow, mul_comm]
    gcongr; exact le_self_pow₀ (one_le_exp l.le) two_ne_zero

theorem tendsto_pole (h : Bump φ) (ne : p ≠ 0) : Tendsto (pole φ · p) (Bornology.cobounded _) (𝓝 0) := by
  obtain ⟨C, a⟩ := sliced_le h ne
  obtain ⟨R, D, -, b⟩ := blur_far h 1
  have this (P : Vec n) : Tendsto (blur φ · P) (comap norm atTop) (𝓝 0) := squeeze_zero_norm' ((tendsto_comap.eventually_ge_atTop R).mono (b · P))
    (by simpa using ((tendsto_norm_cobounded_atTop (E := Vec n)).const_div_atTop ‖P‖).const_mul D)
  rw [← comap_norm_atTop, ← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun v => (integrable_sliced h v ne).1) (.of_forall fun v => .of_forall (a v))
    ((integrable_exp_abs one_pos).const_mul C) (.of_forall fun τ => ?_)
  unfold sliced; split_ifs
  · simpa using (this _).sub (this 0)
  · simpa using this _

theorem blur_const_mul (c : ℝ) (φ : Vec n → ℝ) (v P) : blur (fun v => c * φ v) v P = c * blur φ v P := by
  simp only [blur_eq, mul_left_comm _ c, integral_const_mul]

theorem pole_const_mul (c : ℝ) (φ : Vec n → ℝ) (v P) : pole (fun v => c * φ v) v P = c * pole φ v P := by
  simp only [pole, sliced, blur_const_mul, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

theorem exists_pole_ne (ne : p ≠ 0) (K) : ∃ φ, Regular p K φ ∧ ∃ᶠ v in Bornology.cobounded _, pole φ v p ≠ 0 := by
  have lim : Tendsto (fun j : ℕ => (j : ℂ) • p) atTop (Bornology.cobounded _) := by
    rw [← tendsto_norm_atTop_iff_cobounded]; simpa [norm_smul] using tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 ne)
  suffices ∃ φ, Regular p K φ ∧ ∃ᶠ j : ℕ in atTop, pole φ ((j : ℂ) • p) p ≠ 0 from this.imp fun _ h => ⟨h.1, lim.frequently h.2⟩
  induction K with
  | zero =>
    let B : ContDiffBump (0 : Vec n) := default
    have b : Bump B := ⟨B.contDiff, B.hasCompactSupport⟩
    refine ⟨B, b, ((lim.eventually (eventually_cobounded_le_norm B.rOut)).mono fun j l => ?_).frequently⟩
    have e : sliced B ((j : ℂ) • p) p = fun τ => blur B ((j : ℂ) • p) (exp τ • p) := by ext; simp [sliced, B.zero_of_le_dist (x := (j : ℂ) • p) (by simpa using l)]
    have nn (v P : Vec n) (ζ : ℂ) : 0 ≤ gauss ζ * B (v + ζ • P) := mul_nonneg (gauss_pos _).le B.nonneg
    rw [pole, e]
    refine (integral_pos_of_integrable_nonneg_nonzero (x := 0) (continuous_blur b (by fun_prop) (by fun_prop)) (e ▸ integrable_sliced b _ ne) (fun _ => integral_nonneg (nn _ _)) ?_).ne'
    refine (integral_pos_of_integrable_nonneg_nonzero (x := -(j : ℂ)) (continuous_gauss.mul (b.continuous.comp (by fun_prop))) (integrable_blur b _ _) (nn _ _) ?_).ne'
    simp [(gauss_pos _).ne', B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
  | succ K ih =>
    obtain ⟨φ, r, f⟩ := ih
    have b := r.bump
    refine ⟨_, ⟨φ, r, rfl⟩, ?_⟩
    contrapose! f
    have step {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 0)) (e : ∀ᶠ j in atTop, u (j + 1) - u j = 0) : ∀ᶠ j in atTop, u j = 0 := by
      filter_upwards [eventually_forall_ge_atTop.2 e] with j e
      refine tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := j) fun k l => ?_) t
      induction k, l using Nat.le_induction with
      | base => rfl
      | succ k l ih => linarith [e k l]
    have t := (tendsto_pole b ne).comp lim
    refine step t (step (by simpa using (t.comp (tendsto_add_atTop_nat 1)).sub t) (((tendsto_add_atTop_nat 1).eventually f).mono fun j e => ?_))
    rw [show nabla p φ = fun v => 2 * φ v + -1 * (φ (v + p) + φ (v + -p)) by ext; rw [nabla]; ring,
      pole_add (b.const_mul 2) (((b.shift _).add (b.shift _)).const_mul _) _ ne, pole_const_mul, pole_const_mul, pole_add (b.shift _) (b.shift _) _ ne, pole_shift, pole_shift] at e
    simp only [Function.comp, Nat.cast_succ, add_smul, one_smul, add_neg_cancel_right] at e ⊢
    linarith

variable [NeZero n]

variable (n) in
def axis : Vec n := Pi.single 0 1

@[simp] theorem axis_zero : axis n 0 = 1 := by simp [axis]

theorem len_axis : len (axis n) = 1 := by simp [len_eq, axis]

theorem axis_ne : axis n ≠ 0 := by simp [axis]

structure Upper (q : Vec n) : Prop where
  len_eq : len q = 1
  real : q 0 = ‖q 0‖

def sine (q : Vec n) : ℝ := ∑ i ∈ Finset.univ.erase 0, ‖q i‖ ^ 2

theorem sine_nonneg (q : Vec n) : 0 ≤ sine q := by unfold sine; positivity

theorem sine_add (q : Vec n) : ‖q 0‖ ^ 2 + sine q = len q ^ 2 := by rw [len_sq, sine, Finset.add_sum_erase _ (‖q ·‖ ^ 2) (Finset.mem_univ _)]

theorem sine_le (q : Vec n) : sine q ≤ n * ‖q - axis n‖ ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ (‖q - axis n‖ ^ 2) fun i h => ?_).trans ?_
  · gcongr; simpa [axis, Finset.ne_of_mem_erase h] using norm_le_pi_norm (q - axis n) i
  · rw [nsmul_eq_mul]; gcongr; simp

theorem Upper.first_le (h : Upper q) : ‖q 0 - 1‖ ≤ sine q := by
  have := sine_add q; have l := (norm_le_pi_norm q 0).trans (norm_le_len q)
  rw [h.len_eq] at this l
  rw [h.real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; nlinarith [norm_nonneg (q 0)]

theorem Upper.sine_le (h : Upper q) : sine q ≤ 1 := by have := sine_add q; rw [h.len_eq] at this; nlinarith

theorem Upper.le_sine (h : Upper q) : ‖q - axis n‖ ^ 2 ≤ sine q := by
  refine (le_sqrt (norm_nonneg _) (sine_nonneg q)).1 ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i => le_sqrt_of_sq_le ?_)
  obtain rfl | e := eq_or_ne i 0
  · rw [Pi.sub_apply, axis_zero]; nlinarith [h.first_le, h.sine_le, norm_nonneg (q 0 - 1)]
  · exact le_of_eq_of_le (by simp [axis, e]) (Finset.single_le_sum (f := (‖q ·‖ ^ 2)) (fun _ _ => sq_nonneg _) (Finset.mem_erase.2 ⟨e, Finset.mem_univ _⟩))

def squeeze (η : ℝ) (q : Vec n) : Vec n := fun i => (if i = 0 then 1 else (η : ℂ)) * q i

def squeezeEquiv {η : ℝ} (h : η ≠ 0) : Vec n ≃ₗ[ℂ] Vec n :=
  .piCongrRight fun i => .smulOfNeZero ℂ ℂ (if i = 0 then 1 else (η : ℂ)) (by split_ifs <;> simp [h])

theorem squeezeEquiv_apply {η : ℝ} (h : η ≠ 0) (q : Vec n) : squeezeEquiv h q = squeeze η q := rfl

@[simp] theorem squeeze_first (η) (q : Vec n) : squeeze η q 0 = q 0 := by simp [squeeze]

@[simp] theorem squeeze_axis (η) : squeeze η (axis n) = axis n := by ext i; by_cases h : i = 0 <;> simp [squeeze, axis, h]

theorem sine_squeeze (η) (q : Vec n) : sine (squeeze η q) = η ^ 2 * sine q := by
  rw [sine, sine, Finset.mul_sum]; exact Finset.sum_congr rfl fun i h => by simp [squeeze, Finset.ne_of_mem_erase h, mul_pow]

theorem pole_even (h : Regular (axis n) 8 β) : ∃ C > 0, ∀ q, Upper q → 2 * pole β 0 (axis n) - C * sine q ≤ pole β 0 q + pole β 0 (squeeze (-1) q) := by
  obtain ⟨ℓ, -, C, c, b⟩ := exists_slope h len_axis 0
  refine ⟨2 * C + 2 * ‖ℓ‖ + 1, by positivity, fun q u => ?_⟩
  have s : sine (squeeze (-1) q) = sine q := by simp [sine_squeeze]
  have u' : Upper (squeeze (-1) q) := ⟨(sq_eq_sq₀ (len_nonneg _) zero_le_one).1 (by rw [← sine_add, s, squeeze_first, sine_add, u.len_eq]), by simpa using u.real⟩
  have b1 := (abs_le.1 (b 0 _ u.len_eq)).1; have b2 := (abs_le.1 (b 0 _ u'.len_eq)).1
  simp only [add_zero, norm_zero] at b1 b2
  have e : ((0 : Vec n), q - axis n) + (0, squeeze (-1) q - axis n) = (0, (2 * (q 0 - 1)) • axis n) := by
    ext i; simp; by_cases h : i = 0 <;> simp [squeeze, axis, h]; ring
  have : |ℓ (0, q - axis n) + ℓ (0, squeeze (-1) q - axis n)| ≤ ‖ℓ‖ * (2 * sine q) := by
    rw [← map_add, e]; refine (ℓ.le_opNorm _).trans ?_; gcongr; simpa [norm_smul, axis, Pi.norm_single] using u.first_le
  nlinarith [(abs_le.1 this).1, u.le_sine, u'.le_sine, sine_nonneg q]

theorem pole_gap (h : Regular (axis n) 8 β) (z : 0 < β 0) : ∃ η ≠ 0, ∀ q, Upper q →
    2 * pole β 0 (axis n) + β 0 / 2 * sine q ≤ pole β 0 (squeeze η q) + pole β 0 (squeeze (-η) q) := by
  obtain ⟨C, c, b⟩ := pole_even h
  have lim := (show Continuous fun η : ℝ => η ^ 2 * (β 0 + C * exp (C / β 0 + 1)) by fun_prop).tendsto' 0 0 (by simp)
  obtain ⟨η, small, η0 : 0 < η⟩ := (((lim.eventually_le_const (half_pos z)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨η, η0.ne', fun q u => ?_⟩
  have ne {η : ℝ} (e : η ≠ 0) : squeeze η q ≠ 0 := (squeezeEquiv e).map_ne_zero_iff.2 fun e => by simpa [e, len] using u.len_eq
  have l0 := len_pos (ne η0.ne')
  have e1 := sine_add (squeeze η q); have e2 := sine_add q; have s0 := sine_nonneg q
  rw [squeeze_first, sine_squeeze] at e1; rw [u.len_eq] at e2
  generalize hl : len (squeeze η q) = l at l0 e1
  have nl : ‖(l : ℂ)⁻¹‖ = l⁻¹ := by simp [l0.le]
  have key := b ((l : ℂ)⁻¹ • squeeze η q) ⟨by rw [len_smul, nl, hl]; field_simp, by rw [Pi.smul_apply, norm_smul, nl]; simp [← u.real]⟩
  have e3 : squeeze (-1) ((l : ℂ)⁻¹ • squeeze η q) = (l : ℂ)⁻¹ • squeeze (-η) q := by ext i; by_cases h : i = 0 <;> simp [squeeze, h]
  have e4 : sine ((l : ℂ)⁻¹ • squeeze η q) = (l ^ 2)⁻¹ * (η ^ 2 * sine q) := by
    rw [← sine_squeeze]; simp only [sine, Pi.smul_apply, norm_smul, nl, mul_pow, inv_pow, Finset.mul_sum]
  rw [e3, e4, pole_smul h.bump _ (ne η0.ne') (by simpa using l0.ne'), pole_smul h.bump _ (ne (neg_ne_zero.2 η0.ne')) (by simpa using l0.ne'), nl, log_inv] at key
  suffices β 0 / 2 * sine q + C * ((l ^ 2)⁻¹ * (η ^ 2 * sine q)) ≤ β 0 * -log (l ^ 2) by rw [log_pow] at this; push_cast at this; linarith
  obtain k | k := le_total (-log (l ^ 2)) (C / β 0 + 1)
  · rw [← log_inv, log_le_iff_le_exp (by positivity)] at k
    grw [k, log_le_sub_one_of_pos (pow_pos l0 2)]
    nlinarith [mul_le_mul_of_nonneg_right small s0]
  · have : (l ^ 2)⁻¹ * (η ^ 2 * sine q) ≤ 1 := inv_mul_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
    grw [this, ← k, u.sine_le]; rw [mul_add, mul_div_cancel₀ _ z.ne']; linarith

end FormsAsCovers.Infinity.Unit
