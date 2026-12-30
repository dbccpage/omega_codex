import Gln.GaussianModel.Arakelov.Currents.HilbertFunctionEstimate

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real Topology
open Fintype (card)
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A}
  {D E : MetrisedLineBundle σ ι} {v χ : MetrisedLineBundle σ ι → ℝ} {ρ : (ι → ℚ) → ℝ} {f g : (σ → ℂ) → ℝ} {c : ℝ} {a b : ℕ}

variable (σ) in
def inner := wide σ 1 + (card σ + 2) + 1

variable (σ) in
def outer := 2 * inner σ + 1

variable (Y) in
structure IsVolume (v : MetrisedLineBundle σ ι → ℝ) (ρ : (ι → ℚ) → ℝ) : Prop where
  const : ∀ D ∈ Y.ball (outer σ), ∀ c, v (D + .const c) = v D + c * ρ D.1
  mono : ∀ D ∈ Y.ball (outer σ), ∀ f, (0, f) ∈ Y.ball 1 → (∀ x : Y.sphere, 0 ≤ f x) → v D ≤ v (D + (0, f))
  lives : ∀ w ≤ outer σ, ∃ K ≥ 0, ∀ f V, (0, f) ∈ Y.ball 1 → (∀ x : Y.sphere, 0 ≤ f x ∧ (0 < f x → ∃ y ∈ V, Same x y)) →
    Y.Lives (fwdDiff (0, f) v) V w (K * fwdDiff (0, f) v ((w + (card σ + 2) + 1) • MetrisedLineBundle.unit))

theorem Same.refl (x : Y.sphere) : Same x x := ⟨1, by simp⟩

theorem ball_le (h : D ∈ Y.ball a) (l : a ≤ b := by simp only [inner, outer]; omega) : D ∈ Y.ball b := ball_mono h (mod_cast l)

theorem ball_succ (h : D ∈ Y.ball a) (k : E ∈ Y.ball 1) : D + E ∈ Y.ball (a + 1 : ℕ) := by push_cast; exact ball_add h k

theorem ball_inner (h : D ∈ Y.ball 1) : D ∈ Y.ball (inner σ) := ball_le (a := 1) h

theorem nsmul_unit_mem (n : ℕ) : n • .unit ∈ Y.ball n := by simpa only [mul_one] using ball_nsmul unit_mem_ball n

theorem eventually_div (h : (0, f) ∈ Y.bounded) {t} (p : 0 < t := by simp) : ∀ᶠ q : ℕ in atTop, (0, (q : ℚ)⁻¹ • f) ∈ Y.ball t := by
  simpa only [Prod.smul_mk, smul_zero] using eventually_narrow h p

theorem const_bounded (c : ℝ) : (0, fun _ => c) ∈ Y.bounded := ⟨_, const_mem_ball c⟩

theorem exists_abs_le (h : (0, f) ∈ Y.bounded) : ∃ c, ∀ x : Y.sphere, |f x| ≤ c :=
  (isCompact_range (continuous_bounded h).abs).bddAbove.imp fun _ h x => h ⟨x, rfl⟩

theorem div_mem (q : ℕ) {t} (h : t ∈ Set.Icc 0 c) : (q : ℚ)⁻¹ • t ∈ Set.Icc 0 ((q : ℚ)⁻¹ • c) := ⟨smul_nonneg (by simp) h.1, smul_le_smul_of_nonneg_left h.2 (by simp)⟩

namespace Smooth
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z W : (σ → ℂ) → F}

theorem const (c : F) : Y.Smooth fun _ => c := ⟨fun _ => rfl, fun _ => contDiffAt_const⟩

theorem add (s : Y.Smooth Z) (t : Y.Smooth W) : Y.Smooth fun x => Z x + W x := ⟨fun e => by rw [s.same e, t.same e], fun x => (s.diff x).add (t.diff x)⟩

theorem sub (s : Y.Smooth Z) (t : Y.Smooth W) : Y.Smooth fun x => Z x - W x := ⟨fun e => by rw [s.same e, t.same e], fun x => (s.diff x).sub (t.diff x)⟩

theorem smul (s : Y.Smooth f) (t : Y.Smooth W) : Y.Smooth fun x => f x • W x := ⟨fun e => by rw [s.same e, t.same e], fun x => (s.diff x).smul (t.diff x)⟩

theorem mul (s : Y.Smooth f) (t : Y.Smooth g) : Y.Smooth fun x => f x * g x := s.smul t

theorem sum {κ : Type} {Z : κ → _ → F} (h : ∀ k, Y.Smooth (Z k)) (s) : Y.Smooth fun x => ∑ k ∈ s, Z k x :=
  ⟨fun e => sum_congr rfl fun k _ => (h k).same e, fun x => .sum fun k _ => (h k).diff x⟩

end Smooth

variable (v) in
def slope (D : MetrisedLineBundle σ ι) (f : (σ → ℂ) → ℝ) (q : ℕ) : ℝ := q * fwdDiff (0, (q : ℚ)⁻¹ • f) v D

def rate (n j : ℕ) : ℝ := (Lagrange.basis (range (n + 1)) Nat.cast j).derivative.eval 0

namespace IsVolume
variable (h : Y.IsVolume v ρ)
include h

theorem diff_mem (m : D ∈ Y.ball (2 * inner σ : ℕ)) (i : (0, f) ∈ Y.ball 1) (l : ∀ x : Y.sphere, f x ∈ Set.Icc 0 c) : fwdDiff (0, f) v D ∈ Set.Icc 0 (c * ρ D.1) := by
  have := h.mono _ (ball_succ m i) (fun x => c + -f x) (by simpa [MetrisedLineBundle.const] using! ball_add (const_mem_ball c) (ball_neg i)) fun x => by simpa using (l x).2
  rw [show D + (0, f) + (0, fun x => c + -f x) = D + .const c by ext <;> simp; ring, h.const D (ball_le m)] at this
  exact ⟨sub_nonneg.2 (h.mono D (ball_le m) f i (l · |>.1)), sub_le_iff_le_add'.2 this⟩

theorem slope_mem (m : D ∈ Y.ball (inner σ)) (i : (0, f) ∈ Y.bounded) (l : ∀ x : Y.sphere, f x ∈ Set.Icc 0 c) : ∀ᶠ q in atTop, slope v D f q ∈ Set.Icc 0 (c * ρ D.1) := by
  filter_upwards [eventually_gt_atTop 0, eventually_div i one_pos] with q p i
  have := h.diff_mem (c := (q : ℚ)⁻¹ • c) (ball_le m) i fun x => div_mem q (l x)
  exact ⟨mul_nonneg q.cast_nonneg this.1, by grw [slope, this.2]; simp [Rat.smul_def, mul_assoc, p.ne']⟩

theorem lives_at : ∃ K, ∀ D ∈ Y.ball (inner σ), ∀ f c, (0, f) ∈ Y.ball 1 → (∀ x : Y.sphere, f x ∈ Set.Icc 0 c) → Y.Lives (fwdDiff (0, f) v <| D + ·) .univ (wide σ 1) (c * K) := by
  obtain ⟨K, K0, H⟩ := h.lives (inner σ + wide σ 1) (by simp only [inner, outer]; omega)
  refine ⟨K * ρ ((inner σ + wide σ 1 + (card σ + 2) + 1) • .unit : MetrisedLineBundle σ ι).1, fun D m f c i l => ?_⟩
  have H := H f .univ i fun x => ⟨(l x).1, fun _ => ⟨x, trivial, .refl x⟩⟩
  refine ⟨fun E k => (H.le _ (ball_mono (ball_add m k) (by norm_cast; omega))).trans ?_, fun n l E j c D' k => ?_⟩
  · grw [(h.diff_mem (ball_le (nsmul_unit_mem (inner σ + wide σ 1 + (card σ + 2) + 1))) i l).2, mul_left_comm]
  · simpa only [fwdDiff_iter_eq_sum_shift, add_assoc] using H.diff n l E j c _ (ball_mono (ball_add m k) (by simp))

theorem slope_add (m : D ∈ Y.ball (inner σ)) (i : (0, f) ∈ Y.bounded) (j : (0, g) ∈ Y.bounded) (l : ∀ x : Y.sphere, 0 ≤ f x) :
    Tendsto (fun q => slope v D (f + g) q - slope v D f q - slope v D g q) atTop (𝓝 0) := by
  obtain ⟨b, ray⟩ := Y.exists_ray 1
  obtain ⟨K, H⟩ := h.lives_at
  obtain ⟨c, le⟩ := exists_abs_le i
  obtain ⟨n, n0, j⟩ := ((eventually_gt_atTop 0).and (eventually_div j one_pos)).exists
  refine squeeze_zero_norm' (a := fun q : ℕ => ∑ j ∈ range (card σ + 1), ∑ k ∈ range (card σ + 1), c * K * ‖(b j k).eval (n / q : ℝ) - (b j k).eval 0‖) ?_
    ((Continuous.tendsto' (f := fun t => ∑ j ∈ range (card σ + 1), ∑ k ∈ range (card σ + 1), c * K * ‖(b j k).eval t - (b j k).eval 0‖) (by fun_prop) 0 0 (by simp)).comp
      (tendsto_const_div_atTop_nhds_zero_nat _))
  filter_upwards [eventually_ge_atTop n, eventually_div i one_pos] with q big i
  have q0 := n0.trans_le big
  obtain ⟨a, le, e⟩ := ray (H D m _ ((q : ℚ)⁻¹ • c) i fun x => div_mem q ⟨l x, le_of_abs_le (le x)⟩) _ j
  rw [show _ - slope v D g q = ∑ j ∈ range (card σ + 1), ∑ k ∈ range (card σ + 1), q * a j k * ((b j k).eval (n / q : ℝ) - (b j k).eval 0) by
    have := congr(q * ($(e (n / q) (by positivity) (div_le_one_of_le₀ (mod_cast big) q.cast_nonneg)) - $(e 0 le_rfl zero_le_one)))
    rw [Prod.smul_mk, smul_smul, show (n / q * (n : ℚ)⁻¹ : ℚ) = (q : ℚ)⁻¹ by field_simp, zero_smul] at this
    convert this using 1
    · simp [slope, fwdDiff, add_assoc, add_comm _ (_ • g)]; ring
    · simp [mul_sub, mul_sum, mul_assoc]]
  exact norm_sum_le_of_le _ fun j m => norm_sum_le_of_le _ fun k n => norm_mul_le_of_le
    ((norm_mul_le_of_le le_rfl (le j m k n)).trans_eq (by simp [Rat.smul_def]; field_simp)) le_rfl

theorem slope_const (m : D ∈ Y.ball (inner σ)) (i : (0, f) ∈ Y.bounded) (c) : ∀ᶠ q in atTop, slope v D (f · + c) q = slope v D f q + c * ρ D.1 := by
  filter_upwards [eventually_gt_atTop 0, eventually_div i one_pos] with q p i
  rw [slope, fwdDiff, show D + (0, (q : ℚ)⁻¹ • (f · + c)) = D + (0, (q : ℚ)⁻¹ • f) + .const (c / q) by ext <;> simp [Rat.smul_def]; ring, h.const _ (ball_le (ball_succ m i))]
  simp [slope, fwdDiff]; field_simp; ring

omit h in
variable (Y) in
theorem eventually_rate : ∀ᶠ n : ℕ in atTop, ∀ {v ρ}, Y.IsVolume v ρ → ∀ D ∈ Y.ball (inner σ), ∀ f, (0, f) ∈ Y.ball (2 * n + 1)⁻¹ → ∀ m : ℕ,
    Tendsto (slope v D ((m : ℚ) • f)) atTop (𝓝 (m * ∑ j ∈ range (n + 1), v (D + (0, (j : ℚ) • f)) * rate n j)) := by
  obtain ⟨b, ray⟩ := Y.exists_ray 1
  filter_upwards [(eventually_all_finset (range (card σ + 1))).2 fun j _ => (eventually_all_finset (range (card σ + 1))).2 fun k _ => eventually_gt_atTop (b j k).natDegree]
    with n deg v ρ h D d f i m
  have mem {f} (i : (0, f) ∈ Y.ball (2 * n + 1)⁻¹) {t : ℚ} (a : 0 ≤ t) (b : t ≤ 2 * n + 1) : (0, t • f) ∈ Y.ball 1 := by
    simpa using ball_mono (ball_smul i a) (mul_inv_le_one_of_le₀ b (by positivity))
  obtain ⟨c, le⟩ := exists_abs_le ⟨_, i⟩
  have j : (0, (f · + c)) ∈ Y.ball (2 * n + 1)⁻¹ := by simpa [MetrisedLineBundle.const] using! ball_add i (const_mem_ball c)
  have poly {t} := eq_lagrange (f := fun t => v (D + (0, t • f))) (t := t) (le_refl n) fun q s k => by
    obtain ⟨K, H⟩ := h.lives_at
    have one := q.cast_inv_le_one (α := ℚ)
    have n0 := n.cast_nonneg (α := ℚ)
    obtain ⟨a, -, e⟩ := ray (H D d _ ((q : ℚ)⁻¹ • (c + c)) (mem j (t := (q : ℚ)⁻¹) (by simp) (by linarith)) fun x =>
      div_mem (t := f x + c) q (by constructor <;> linarith [abs_le.1 (le x)])) _ (mem i (by positivity) le_rfl)
    have z := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (n := n) (P := (∑ j ∈ range (card σ + 1), ∑ k ∈ range (card σ + 1), a j k • b j k -
      .C (c / q * ρ D.1)).comp (.C ((q : ℝ)⁻¹ / (2 * n + 1)) * .X + .C (s / (2 * n + 1) : ℝ))) <| by
        grw [Polynomial.natDegree_comp, Polynomial.natDegree_linear_le, mul_one, Polynomial.natDegree_sub_C]
        exact Nat.lt_of_le_pred (deg 0 (by simp) 0 (by simp)).bot_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j x =>
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun k y => (Polynomial.natDegree_smul_le ..).trans (Nat.le_pred_of_lt (deg j x k y)))) 0
    refine .trans ?_ z
    rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun l r => congrArg _ ?_
    have t0 : 0 ≤ s + l • (q : ℚ)⁻¹ := add_nonneg k.1 (by positivity)
    have t1 : s + l • (q : ℚ)⁻¹ ≤ 2 * n := by grw [k.2, one, mem_range_succ_iff.1 r]; simp [two_mul]
    have e := e ((s + l • (q : ℚ)⁻¹) / (2 * n + 1)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    rw [Polynomial.eval_comp, show Polynomial.eval _ (_ + Polynomial.C _) = (((s + l • (q : ℚ)⁻¹) / (2 * n + 1) : ℚ) : ℝ) by simp; ring]
    generalize s + l • (q : ℚ)⁻¹ = t at t0 t1 e
    rw [Prod.smul_mk, smul_zero, smul_smul, div_mul_cancel₀ _ (by positivity), fwdDiff,
      show D + (0, t • f) + (0, (q : ℚ)⁻¹ • (f · + c)) = D + (0, (t + (q : ℚ)⁻¹) • f) + .const (c / q) by ext <;> simp [Rat.smul_def]; ring,
      h.const _ (ball_le (ball_succ d (mem i (by positivity) (by linarith))))] at e
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, ← e]; simp [fwdDiff]; ring
  obtain rfl | m0 := m.eq_zero_or_pos
  · unfold slope; simp [fwdDiff, Prod.mk_zero_zero]
  refine (((HasDerivAt.fun_sum fun j _ => (Polynomial.hasDerivAt _ 0).const_mul _).tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const (Nat.cast_pos.2 m0)))).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop m] with q l
  have a := @poly (m / q) ⟨by positivity, (div_le_one_of_le₀ (mod_cast l) q.cast_nonneg).trans (Nat.one_le_cast.2 (deg 0 (by simp) 0 (by simp)).bot_lt)⟩
  have b := @poly 0 (by simp)
  push_cast at a b
  simp only [Function.comp, inv_inv, zero_add, inv_div, ← a, ← b]
  simp [slope, fwdDiff, smul_smul, inv_mul_eq_div, Prod.mk_zero_zero]; field_simp

theorem exists_measure (d : D ∈ Y.ball (inner σ)) : ∃ μ : _ →ₗ[ℝ] ℝ, ∀ f, Y.Smooth f → Tendsto (slope v D f) atTop (𝓝 (μ f)) := by
  obtain ⟨n, H⟩ := (eventually_rate Y).exists
  have (f) (s : Y.Smooth f) : ∃ m, Tendsto (slope v D f) atTop (𝓝 m) := by
    obtain ⟨m, p, i⟩ := ((eventually_gt_atTop 0).and (eventually_div (Smooth.mem (D := (0, f)) s) (t := (2 * n + 1)⁻¹) (by positivity))).exists
    exact ⟨_, by simpa [p.ne'] using H h D d _ i m⟩
  choose! μ lim using this
  let C : Submodule ℝ _ := { carrier := {f : _ → ℝ | Y.Smooth f}, zero_mem' := .const 0, add_mem' := .add, smul_mem' := fun c _ => (Smooth.const c).mul }
  have shift {f} (s : Y.Smooth f) c : μ (f · + c) = μ f + c * ρ D.1 :=
    tendsto_nhds_unique_of_eventuallyEq (lim _ (s.add (.const c))) ((lim f s).add_const _) (h.slope_const d (Smooth.mem s) c)
  let a : C →+ ℝ := .mk' (μ ·) fun ⟨f, s⟩ ⟨g, t⟩ => by
    obtain ⟨c, l⟩ := exists_abs_le (Smooth.mem (D := (0, f)) s)
    have k := s.add (.const c)
    have := tendsto_nhds_unique (((lim _ (k.add t)).sub (lim _ k)).sub (lim g t)) (h.slope_add d (Smooth.mem k) (Smooth.mem t) fun x => by linarith [abs_le.1 (l x)])
    simp only [add_right_comm _ c, shift s, shift (s.add t)] at this
    change μ (fun x => f x + g x) = _; linarith
  have le (f : C) c (l : ∀ x : Y.sphere, |f.1 x| ≤ c) : |a f| ≤ c * ρ D.1 := by
    have k := f.2.add (.const c)
    have := isClosed_Icc.mem_of_tendsto (lim _ k) (h.slope_mem (c := 2 * c) d (Smooth.mem k) fun x => by constructor <;> linarith [abs_le.1 (l x)])
    rw [shift f.2] at this
    exact (abs_le (a := μ f)).2 ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨L, e⟩ := LinearMap.exists_extend (K := ℝ) (p := C) ⟨a.toAddHom, fun t f => by
    obtain ⟨c, l⟩ := exists_abs_le (Smooth.mem (Y := Y) (D := (0, f.1)) f.2)
    simpa using map_real_smul (a.comp ((smulAddHom ℝ C).flip f)) (AddMonoidHomClass.continuous_of_bound _ (c * ρ D.1) fun t =>
      (le (t • f) (‖t‖ * c) fun x => norm_mul_le_of_le (le_refl ‖t‖) (l x)).trans_eq (by ring)) t 1⟩
  exact ⟨L, fun f s => (show L f = μ f from congr($e ⟨f, s⟩)) ▸ lim f s⟩

open Classical in
def measure (D : MetrisedLineBundle σ ι) : ((σ → ℂ) → ℝ) →ₗ[ℝ] ℝ := if d : D ∈ Y.ball (inner σ) then (h.exists_measure d).choose else 0

section
variable (d : D ∈ Y.ball (inner σ))
include d

theorem tendsto (s : Y.Smooth f) : Tendsto (slope v D f) atTop (𝓝 (h.measure D f)) := by rw [measure, dite_eq_left d]; exact (h.exists_measure d).choose_spec f s

theorem measure_mono (s : Y.Smooth f) (t : Y.Smooth g) (l : ∀ x : Y.sphere, f x ≤ g x) : h.measure D f ≤ h.measure D g := by
  obtain ⟨c, k⟩ := exists_abs_le (Smooth.mem (D := (0, g - f)) (t.sub s))
  rw [← sub_nonneg, ← map_sub]
  exact (isClosed_Icc.mem_of_tendsto (h.tendsto d (t.sub s)) (h.slope_mem d (Smooth.mem (t.sub s)) fun x => ⟨sub_nonneg.2 (l x), le_of_abs_le (k x)⟩)).1

theorem measure_congr (s : Y.Smooth f) (t : Y.Smooth g) (l : ∀ x : Y.sphere, f x = g x) : h.measure D f = h.measure D g :=
  (h.measure_mono d s t (l · |>.le)).antisymm (h.measure_mono d t s (l · |>.ge))

theorem measure_const (c) : h.measure D (fun _ => c) = c * ρ D.1 := tendsto_nhds_unique_of_eventuallyEq (h.tendsto d (.const c)) tendsto_const_nhds <|
  (h.slope_const d (const_bounded 0) c).mono fun _ e => by simpa [slope, fwdDiff, ← Pi.zero_def, Prod.mk_zero_zero] using e

theorem abs_measure_le (s : Y.Smooth f) (t : Y.Smooth g) (l : ∀ x : Y.sphere, |f x| ≤ g x) : |h.measure D f| ≤ h.measure D g :=
  abs_le.2 ⟨by rw [← map_neg]; exact h.measure_mono d (t.comp fun _ => contDiff_neg.contDiffAt) s fun x => (abs_le.1 (l x)).1, h.measure_mono d s t fun x => le_of_abs_le (l x)⟩
end

def integral (D : MetrisedLineBundle σ ι) : ((σ → ℂ) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨h.measure D (f · |>.re), h.measure D (f · |>.im)⟩
  map_add' _ _ := Complex.ext (map_add (h.measure D) ..) (map_add (h.measure D) ..)
  map_smul' c f := by apply Complex.ext <;> simp only [RingHom.id_apply, smul_eq_mul (α := ℂ), Complex.mul_re, Complex.mul_im] <;>
    simp only [← smul_eq_mul (α := ℝ), ← map_smul, ← map_add, ← map_sub] <;> rfl

theorem integral_ofReal : h.integral D (f ·) = h.measure D f := Complex.ext rfl (map_zero (h.measure D))

theorem norm_integral_le (d : D ∈ Y.ball (inner σ)) {f : _ → ℂ} (s : Y.Smooth f) (t : Y.Smooth g) (l : ∀ x : Y.sphere, ‖f x‖ ≤ g x) : ‖h.integral D f‖ ≤ 2 * h.measure D g :=
  (Complex.norm_le_abs_re_add_abs_im _).trans <| (add_le_add (h.abs_measure_le d (s.comp fun _ => Complex.reCLM.contDiff.contDiffAt) t fun x => (Complex.abs_re_le_norm _).trans (l x))
    (h.abs_measure_le d (s.comp fun _ => Complex.imCLM.contDiff.contDiffAt) t fun x => (Complex.abs_im_le_norm _).trans (l x))).trans (two_mul _).ge

theorem sum_integral [Y.Manifold] {f : κ → _ → ℂ} {D : κ → MetrisedLineBundle σ ι} (s : ∀ k, Y.Smooth (f k)) (t : ∀ k, Y.Smooth (D k).2) (d : ∀ k, D k ∈ Y.ball 1)
    (z : ∀ x : Y.sphere, Cancels x (f · x) D) : ∑ k, h.integral (D k) (f k) = 0 := by
  obtain ⟨K, -, H⟩ := h.lives (wide σ 1) (by simp only [inner, outer]; omega)
  let ν := K • h.measure (inner σ • .unit) + ∑ k, (2 : ℝ) • h.measure (D k)
  suffices ∀ ε > 0, ‖∑ k, h.integral (D k) (f k)‖ ≤ ε * ν 1 by
    simpa using ge_of_tendsto (show ContinuousWithinAt (· * ν 1) (.Ioi 0) 0 by fun_prop) (eventually_mem_nhdsWithin.mono this)
  intro ε p
  choose V near est using fun x => (z x).estimate (w := 1) t d one_pos p
  have d k := ball_inner (d k)
  obtain ⟨J, y, g, smooth, pos⟩ := exists_partition fun x => inter_mem (near x) <| eventually_all.2 fun k =>
    Metric.tendsto_nhds.1 (((s k).diff x).continuousAt.comp continuousAt_subtype_val) ε p
  have sum := Smooth.sum smooth univ
  have one : ν 1 = ν (∑ j, g j) := by
    have e {D} (d : D ∈ Y.ball (inner σ)) : h.measure D (∑ j, g j) = h.measure D 1 := by rw [sum_fn]; exact h.measure_congr d sum (.const 1) (pos · |>.1)
    simp [-map_sum, ν, e (d _), e (nsmul_unit_mem _), -nsmul_eq_mul]
  have split k : h.integral (D k) (f k) = ∑ j, h.integral (D k) (g j • f k) := by
    rw [← map_sum, ← sum_smul, ← sub_eq_zero, ← map_sub, ← norm_le_zero_iff, sum_fn]
    exact (h.norm_integral_le (g := 0) (d k) ((s k).sub (sum.smul (s k))) (.const 0) fun x => by simp only [(pos x).1]; simp).trans (by simp)
  simp only [split]; rw [sum_comm, one, map_sum, mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have a : ‖∑ k, f k (y j) * h.measure (D k) (g j)‖ ≤ ε * (K * h.measure (inner σ • .unit) (g j)) := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun k _ => (h.tendsto (d k) (smooth j)).ofReal.const_mul _).norm
      (((h.tendsto (nsmul_unit_mem _) (smooth j)).const_mul K).const_mul ε) ((eventually_div (Smooth.mem (D := (0, g j)) (smooth j)) one_pos).mono fun q i => ?_)
    have := est (y j) _ _ (H _ _ i fun x => ⟨(div_mem q ⟨((pos x).2 j).1, le_rfl⟩).1, fun l => (((pos x).2 j).2 (pos_of_smul_pos_left (a := (q : ℚ)⁻¹) l (by simp))).imp fun _ h => ⟨h.1.1, h.2⟩⟩)
    simp only [slope, Complex.ofReal_mul, mul_left_comm _ ((q : ℝ) : ℂ), mul_left_comm _ (q : ℝ), ← mul_sum]
    exact norm_mul_le_of_le (by simp) this
  have b k : ‖h.integral (D k) (g j • f k) - f k (y j) * h.measure (D k) (g j)‖ ≤ 2 * h.measure (D k) (ε • g j) := by
    rw [← h.integral_ofReal, ← smul_eq_mul (f k _), ← map_smul, ← map_sub, show g j • f k - _ = fun x => g j x • (f k x - f k (y j)) by ext; simp; ring]
    refine h.norm_integral_le (d k) ((smooth j).smul ((s k).sub (.const _))) ((Smooth.const ε).mul (smooth j)) fun x => ?_
    obtain e | l := ((pos x).2 j).1.eq_or_lt'
    · simp [e]
    obtain ⟨w, m, e⟩ := ((pos x).2 j).2 l
    rw [norm_smul, norm_of_nonneg l.le, mul_comm, ← (s k).same e, ← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (m.2 k).le l.le
  grw [norm_le_norm_add_norm_sub' _ (∑ k, f k (y j) * h.measure (D k) (g j)), a, ← sum_sub_distrib, norm_sum_le_of_le _ fun k _ => b k]
  simp [ν, mul_add, mul_sum, mul_left_comm, -nsmul_eq_mul]

end IsVolume
end Arakelov.Locus
