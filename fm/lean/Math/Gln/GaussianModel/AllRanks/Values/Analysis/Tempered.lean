import Gln.GaussianModel.AllRanks.Values.Analysis.CountableQuotients
import Gln.GaussianModel.AllRanks.Chain.Blocks.Tempered

noncomputable section

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set 𝔸
open Chain (box Loose Radii shrink)
open Test (dilate mirror)

variable {n : ℕ} (c : Loose n) {G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} {f B : Test (Fin n) ℝ} {s t s' t' C : ℝ} {q : ℚˣ} {x : Fin n → 𝔸}

theorem green_dual (f : Test (Fin n) ℝ) (s t) : ∫ x, f x ∂c.fwd.green s t = ∫ ξ, mirror f ξ ∂c.bwd.green (-t) (-s) := by simp [c.dual']

theorem green_le (p : ∀ ξ, 0 ≤ mirror f ξ) (a : s' ≤ s) (b : t ≤ t') : ∫ x, f x ∂c.fwd.green s t ≤ ∫ x, f x ∂c.fwd.green s' t' := by
  rw [green_dual, green_dual]; exact integral_mono_measure (c.bwd.green_mono (neg_le_neg b) (neg_le_neg a)) (.of_forall p) (c.bwd.integrable ..)

theorem green_split (S : Radii n) (f : Test (Fin n) ℝ) (a : s ≤ 0) (b : 0 ≤ t) : ∫ x, f x ∂S.green s t = ∫ x, f x ∂S.green s 0 + ∫ x, f x ∂S.green 0 t := by
  rw [← S.add a b, integral_add_measure (S.integrable ..) (S.integrable ..)]

theorem green_shrink (S : Radii n) (f : Test (Fin n) ℝ) (s t) : ∫ x, shrink 2 f x ∂S.green s t = ∫ x, f x ∂S.green (S.scale 2 s) (S.scale 2 t) := by
  rw [← S.map_smul two_ne_zero, integral_map (continuous_const_smul _).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [Chain.shrink_apply two_ne_zero]

theorem early_le {K} (p : ∀ ξ, 0 ≤ mirror f ξ) (o : ∀ ξ ∈ K, 1 ≤ mirror f ξ) (l : ∀ t, ∫ x, f x ∂c.fwd.green 0 t ≤ C) : c.bwd.early 0 K ≤ .ofReal C := by
  refine (meas_le_lintegral₀ (mirror f).continuous.measurable.ennreal_ofReal.aemeasurable fun ξ m => ENNReal.one_le_ofReal.2 (o ξ m)).trans
    (le_of_tendsto' (c.bwd.tendsto_lintegral_early _ 0) fun s => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (c.bwd.integrable ..) (.of_forall p), c.dual', neg_zero]
  exact ENNReal.ofReal_le_ofReal (l _)

def sweep (f : Test (Fin n) ℝ) (q : ℚ) := (fun p : ℝ × _ => vec (p.1 • real p.2) (q • finite p.2)) '' Icc 0 1 ×ˢ tsupport f

theorem isCompact_sweep (k : HasCompactSupport f) (q) : IsCompact (sweep f q) := (isCompact_Icc.prod k).image (by fun_prop)

theorem integral_step_le {μ ν : Measure (Fin n → 𝔸)} (l : μ ≤ ν) (o : ν (sweep f q) < ⊤) (j) :
    ∫ x, dilate (step j q) f x ∂μ ≤ f.seminorm 0 * ν.real (sweep f q) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := sweep f q) (f := dilate (step j q) f) fun x m => by_contra fun z =>
    m ⟨((2 ^ j)⁻¹, (step j q)⁻¹.1 • x), ⟨⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩, subset_closure z⟩, by simp⟩]
  exact (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const ((l _).trans_lt o) fun _ _ => f.norm_le_seminorm 0 _).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono o.ne (l _)) (f.seminorm_nonneg 0)))

theorem level_real_dilate (t) (f : Test (Fin n) ℝ) : (dilate (idele t 1) f).level ∣ f.level := by
  simpa using Test.level_dilate_dvd (a := idele t 1) one_ne_zero (by simp) (by simp) f

theorem Cont.step_le (g : Cont G) (f : Test (Fin n) ℝ) (q) : ∃ k : ℕ, ∃ C ≥ 0, ∀ j, |G (dilate (step j q) f)| ≤ C * (2 ^ j) ^ k := by
  obtain ⟨h, e⟩ : ∃ h, ∀ j, dilate (step j q) f = dilate (step j 1) h := ⟨dilate (step 0 q) f, fun j => by ext; simp⟩
  obtain ⟨k, C, p, l⟩ := g.le h.level_ne_zero
  refine ⟨k, C * h.seminorm k, mul_nonneg p (h.seminorm_nonneg k), fun j => ?_⟩
  have o : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  grw [e, step, l _ (level_real_dilate ..), Test.seminorm_dilate_le]
  simp [o, inv_le_one_of_one_le₀ o, mul_assoc, mul_comm (h.seminorm k)]

def widen : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ := dilate (step 0 (.mk0 2⁻¹ (by simp)))

theorem widen_apply (f : Test (Fin n) ℝ) (x) : widen f x = f (vec (real x) ((2 : ℚ) • finite x)) := by simp [widen]

theorem widen_eq (l : f.level ∣ 1) (m : finite x ∈ lattice _ 1) : widen f x = f x :=
  (widen_apply ..).trans ((Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩).periodic rfl (by simpa [two_smul]))

theorem widen_translate (l : f.level ∣ 1) (m : finite x ∈ lattice _ 1) : widen (Test.translate x f) = Test.translate x (widen f) := by
  ext y; simp only [widen_apply, Test.translate_apply]
  exact (Test.hasLevel_iff.2 ⟨one_ne_zero, l⟩).periodic rfl (by simpa [smul_sub, two_smul _ (finite x)])

theorem widen_convolution_bump (l : f.level ∣ 1) (b : Bump B 1 1) : widen (cv f B) = cv (widen f) B := by
  ext x; simp only [convolution_comm₂ _ B, widen_apply (cv _ _), convolution_apply₃]
  exact integral_congr_ae (.of_forall fun y => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z =>
    (widen_apply (Test.translate y f) x).symm.trans congr($(widen_translate l (b.mem z).2) x)))

theorem exists_integral_dilate_le_pow (g : Cont G) (k : HasCompactSupport f) (l : f.level ∣ 1) (p : ∀ ξ, 0 ≤ mirror f ξ) (a : GreenFunctionNotTendstoInfinity c.fwd.green (dilate (step 0 q) f))
    (r : ∀ j, Right c.fwd.green G (dilate (step j q) (widen f - f))) : ∃ k : ℕ, ∃ C ≥ 0, ∀ j t, ∫ x, dilate (step j q) f x ∂c.fwd.green 0 t ≤ C * (2 ^ j) ^ k := by
  replace p (j ξ) : 0 ≤ mirror (dilate (step j q) f) ξ := by rw [Test.mirror_dilate]; exact mul_nonneg (pow_pos (inorm_pos _) _).le (p _)
  obtain ⟨M, m⟩ : ∃ M, ∀ j, ∫ x, dilate (step j q) f x ∂c.fwd.green (min (c.fwd.scale 2 0) 0) 0 ≤ M := ⟨_, integral_step_le le_rfl (isCompact_sweep k q).measure_lt_top⟩
  obtain ⟨M', m'⟩ : ∃ M, ∀ s j, ∫ x, dilate (step j q) (widen f - f) x ∂c.fwd.green s 0 ≤ M := by
    refine ⟨_, fun s => integral_step_le (c.fwd.green_le_early le_rfl) (c.begins.early_lt_top 0 (isCompact_sweep (f := widen f - f) ((compact_dilate k _).sub k) q) ?_)⟩
    rintro ⟨⟨_, x⟩, ⟨-, i⟩, e⟩
    refine closure_minimal (by exact fun x z m => z (sub_eq_zero.2 (widen_eq l m))) ((isOpen_lattice one_ne_zero).preimage continuous_finite).isClosed_compl i ?_
    simp [show finite x = 0 by simpa using congrArg finite e]
  obtain ⟨k, A, _, g⟩ := g.step_le (widen f - f) q
  obtain ⟨C₀, a⟩ := a
  obtain ⟨C, o, u, v⟩ : ∃ C ≥ 0, C₀ ≤ C ∧ A + |M + M' + 1| ≤ C := ⟨max _ _, by positivity, le_max_left .., le_max_right ..⟩
  refine ⟨k + 1, C, o, fun j => ?_⟩
  induction j with intro t
  | zero =>
    obtain ⟨t', a, i⟩ := (a.and_eventually (eventually_ge_atTop t)).exists
    exact (green_le c (p 0) le_rfl i).trans (a.trans (by simpa))
  | succ j ih =>
    obtain ⟨s, r, i⟩ := ((r (j + 1) 1 one_pos).and (eventually_le_atBot 0)).exists
    obtain ⟨t', r, a, b⟩ := (r.and_eventually ((eventually_ge_atTop t).and (eventually_ge_atTop 0))).exists
    have e : ∫ x, dilate (step (j + 1) q) (widen f - f) x ∂c.fwd.green 0 t' =
        ∫ x, shrink 2 (dilate (step j q) f) x ∂c.fwd.green 0 t' - ∫ x, dilate (step (j + 1) q) f x ∂c.fwd.green 0 t' := by
      rw [← integral_sub (c.fwd.integrable ..) (c.fwd.integrable ..)]
      simp [Chain.shrink_apply, widen_apply, pow_succ, mul_smul, two_smul, vec_add]
    rw [green_split _ _ i b, e, green_shrink] at r
    have d := green_le c (p j) (min_le_left (c.fwd.scale 2 0) 0) (le_max_left (c.fwd.scale 2 t') 0)
    rw [green_split _ _ (min_le_right ..) (le_max_right ..)] at d
    have w : (1 : ℝ) ≤ (2 ^ (j + 1)) ^ k := one_le_pow₀ (one_le_pow₀ one_le_two)
    have x : C * (2 ^ j) ^ k * 2 ^ j + C * (2 ^ (j + 1)) ^ k * 2 ^ 0 ≤ C * (2 ^ (j + 1)) ^ k * 2 ^ j + C * (2 ^ (j + 1)) ^ k * 2 ^ j := by gcongr <;> simp
    linear_combination x + green_le c (p (j + 1)) (le_refl 0) a + (abs_le.1 r).1 + (abs_le.1 (g (j + 1))).1 + d + m j + m' s (j + 1) + ih (max (c.fwd.scale 2 t') 0) +
      (2 ^ (j + 1)) ^ k * v + |M + M' + 1| * w + le_abs_self (M + M' + 1)

def Poly (q : ℚˣ) (K : Set (Fin n → 𝔸)) : Prop := ∃ k : ℕ, ∃ C ≥ 0, ∀ j, c.bwd.early 0 {ξ | (step j q).1 • ξ ∈ K} ≤ .ofReal (C * (2 ^ j) ^ k)

variable {c}

theorem poly_of_le {k : ℕ} {δ : ℝ} (o : 0 < δ) (_ : 0 ≤ C) (p : ∀ ξ, 0 ≤ mirror f ξ) (h : ∀ j t, ∫ x, dilate (step j q) f x ∂c.fwd.green 0 t ≤ C * (2 ^ j) ^ k) :
    Poly c q {ξ | δ ≤ mirror f ξ} := by
  refine ⟨n + k, δ⁻¹ * |(q.1 : ℝ)| ^ n * C, by positivity, fun j => ?_⟩
  have e (x) : mirror (δ⁻¹ • zoom (step j q) f) x = δ⁻¹ * mirror f ((step j q).1 • x) := by
    rw [map_smul, zoom, map_smul, Test.mirror_dilate, inv_smul_smul₀ (pow_pos (inorm_pos _) _).ne', Test.smul_apply, Test.dilate_apply, inv_inv, smul_eq_mul]
  refine early_le c (f := δ⁻¹ • zoom (step j q) f) (fun x => (mul_nonneg (by positivity) (p _)).trans_eq (e x).symm)
    (fun x m => le_of_le_of_eq ((one_le_inv_mul₀ o).2 m) (e x).symm) fun t => ?_
  have := inorm_pos (step j q)
  simp only [zoom, Test.smul_apply, smul_eq_mul, integral_const_mul]
  grw [h, step, inorm_idele]
  apply le_of_eq; simp [div_pow]; ring

theorem exists_vector {ξ : Fin n → 𝔸} (a : 0 < ‖real ξ‖) (b : ‖real ξ‖ < 2⁻¹) :
    ∃ m, TopologicalSpace.denseSeq _ m ∈ {y | finite y ∈ lattice _ 1 ∧ 1 < ‖real y‖ ∧ (psi (ξ ⬝ᵥ y) : ℂ).re < 1} :=
  (TopologicalSpace.denseRange_denseSeq (Fin n → 𝔸)).exists_mem_open
    (((isOpen_lattice one_ne_zero).preimage continuous_finite).inter ((isOpen_lt continuous_const continuous_real.norm).and (isOpen_lt (by fun_prop) continuous_const)))
    ⟨vec ((2 * ‖real ξ‖ ^ 2)⁻¹ • real ξ) 0, zero_mem _, by rw [real_vec, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; linarith, by
      rw [𝔸.dotProduct_eq, psi_of_mem (by simp), real_vec, inner_smul_right, real_inner_self_eq_norm_sq, mul_inv, inv_mul_cancel_right₀ (by positivity),
        Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, mul_right_comm]
      simp⟩

theorem exists_difference (t : Bump B 1 1) (l : B.level ∣ 1) (i : finite x ∈ lattice _ 1) : ∃ φ : Test (Fin n) ℝ, HasCompactSupport φ ∧ φ.level ∣ 1 ∧ ∫ x, φ x = 0 ∧
    ∀ ξ, mirror (cv (φ - Test.translate x φ) B) ξ = (1 - (psi (ξ ⬝ᵥ x) : ℂ).re) * (2 * mirror B ξ ^ 2) := by
  refine ⟨B - Test.translate (-x) B, t.compact.sub (compact_translate t.compact _), Test.level_sub_dvd l (Test.level_translate_dvd l (by simpa)),
    (integral_sub B.integrable (Test.integrable _)).trans (sub_eq_zero.2 (integral_sub_right_eq_self B _).symm), fun ξ => ?_⟩
  simp only [mirror_convolution _ t.even, map_sub, Test.sub_apply, show Test.translate x (Test.translate (-x) B) = B by ext; simp]
  linear_combination -mirror B ξ * Chain.mirror_translate_add B x ξ

theorem AdmissibleBump.poly (t : AdmissibleBump c.fwd.green G B) (g : Cont G) (q) {ξ} (a : 0 < ‖real ξ‖) (b : ‖real ξ‖ < 2⁻¹) (z : mirror B ξ ≠ 0) : ∃ K ∈ 𝓝 ξ, Poly c q K := by
  obtain ⟨m, i, o, w⟩ := exists_vector a b
  have out (j) := t.out j q m (.inr rfl) fun k => o.not_ge (by simpa [norm_smul] using k.1)
  generalize TopologicalSpace.denseSeq (Fin n → 𝔸) m = y at i w out
  have e (a : 𝔸ˣ) (φ) : dilate a (cv (φ - Test.translate y φ) B) = cv (dilate a φ - Test.translate (a.1 • y) (dilate a φ)) (zoom a B) := by
    rw [dilate_convolution]; exact congrArg (cv · _) (by ext; simp [smul_sub, smul_smul])
  obtain ⟨φ, k, l, v, p⟩ := exists_difference t.1 t.level i
  have d := Test.level_sub_dvd l (Test.level_translate_dvd (a := y) l (by simpa))
  have pos := lt_of_lt_of_eq (mul_pos (sub_pos.2 w) (by positivity)) (p ξ).symm
  replace p (ξ) := le_of_le_of_eq (mul_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans_eq (Circle.norm_coe _))) (by positivity)) (p ξ).symm
  obtain ⟨k, C, o, h⟩ := exists_integral_dilate_le_pow c (q := q) g (hasCompactSupport_convolution (φ := φ - Test.translate y φ) (k.sub (compact_translate k y)) t.compact) (level_convolution_dvd d t.level) p
    (by rw [e]; exact (out 0 _ (compact_dilate k _) (by rw [integral_dilate, v, mul_zero])).1) fun j => by
      rw [widen_convolution_bump d t.1, ← sub_convolution, map_sub, widen_translate l i, sub_sub_sub_comm, ← map_sub, e]
      refine (out j _ (compact_dilate (φ := widen φ - φ) ((compact_dilate k _).sub k) _) ?_).2 fun u m => ?_
      · simp only [integral_dilate, Test.sub_apply, integral_sub (Test.integrable _) φ.integrable, widen, v, mul_zero, sub_self]
      have m : q.1⁻¹ • finite u ∈ lattice _ 1 := by simpa using smul_mem_lattice q.1⁻¹ m.2
      exact ⟨sub_eq_zero.2 (widen_eq l (by simpa)), sub_eq_zero.2 (widen_eq l (by simpa [smul_sub] using sub_mem m i))⟩
  generalize cv (φ - Test.translate y φ) B = f at p pos h
  exact ⟨_, ((mirror f).continuous.tendsto ξ).eventually_const_le (half_lt_self pos), poly_of_le (half_pos pos) o p h⟩

theorem AdmissibleBump.grows (t : AdmissibleBump c.fwd.green G B) (g : Cont G) : c.bwd.Grows := fun y => by
  obtain ⟨δ, p, M, m, b⟩ := Chain.exists_box_subset (((mirror B).continuous.continuousAt.eventually_ne (x := 0) (y := 0) (by simp [t.mass])).and
    (Chain.box_mem_nhds (R := 4⁻¹) (by simp) one_ne_zero))
  obtain ⟨N, z, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice y)).exists
  obtain ⟨k, C, _, h⟩ : Poly c (.mk0 (M * N) (by simp [m, z])) (box δ M ∩ {ξ | δ / 4 ≤ ‖real ξ‖}) := by
    refine ((Chain.isCompact_box ..).inter_right (isClosed_le continuous_const continuous_real.norm)).induction_on ⟨0, 0, le_rfl, by simp⟩
      (fun _ _ s ⟨k, C, p, h⟩ => ⟨k, C, p, fun j => le_trans (measure_mono fun _ m => by exact s m) (h j)⟩) (fun _ _ ⟨k, A, _, a⟩ ⟨l, B, _, b⟩ => ?_) fun ξ ⟨m, l⟩ =>
      (t.poly g _ (lt_of_lt_of_le (by positivity) l) ((b m).2.1.trans_lt (by norm_num)) (b m).1).imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds
    refine ⟨k + l, A + B, by positivity, fun j => (measure_union_le ..).trans ((add_le_add (a j) (b j)).trans ?_)⟩
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr <;> simp [one_le_pow₀]
  refine ⟨0, _, Chain.box_mem_nhds one_pos one_ne_zero, k, C * (2 / δ) ^ k, 3 + δ, fun a l => ?_⟩
  obtain ⟨j, u, v⟩ := exists_nat_pow_near ((one_le_div p).2 (show δ ≤ 1 + ‖a‖ by linarith)) one_lt_two
  refine le_trans (measure_mono fun x ⟨r, s⟩ => ?_) ((h (j + 1)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [le_div_iff₀ p] at u
    rw [div_lt_iff₀ p] at v
    replace r := abs_le.1 ((abs_norm_sub_norm_le (real x) a).trans r)
    replace s := smul_mem_lattice (M * N) (add_mem (one_le_lattice z s) i)
    refine ⟨⟨?_, by simpa [z] using s⟩, ?_⟩
    · simp [norm_smul, inv_mul_le_iff₀]; linarith
    · simp [norm_smul, le_inv_mul_iff₀]; rw [pow_succ]; linarith
  · grw [pow_succ, u, mul_assoc, ← mul_pow, div_mul_comm]

end Grand.Value.Analysis
