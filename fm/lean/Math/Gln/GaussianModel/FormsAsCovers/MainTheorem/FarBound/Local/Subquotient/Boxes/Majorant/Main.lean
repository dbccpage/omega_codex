import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.FinitePlace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallCover

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real Filter Grand Grand.𝔸 Set NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole

variable {n : ℕ}

def BoundsTestsByGauge (o : ℕ) (m : ℝ) (c : Chain n) : Prop := ∀ f : Test (Fin n) ℝ, |c.G f| ≤ f.gauge o * m

theorem BoundsTestsByGauge.mono {o m m'} {c : Chain n} (h : BoundsTestsByGauge o m c) (l : m ≤ m') : BoundsTestsByGauge o m' c := fun f => (h f).trans (mul_le_mul_of_nonneg_left l (f.gauge_nonneg o))

theorem exists_boundsTestsByGauge [NeZero n] (g : GL (Fin n) 𝔸) (k) : ∃ C ≥ 0, ∀ᶠ o in atTop, ∀ ⦃c : Chain n⦄ ⦃B⦄, 0 ≤ B → Halves k B (g • c) → BoundsTestsByGauge o (C * B) c := by
  obtain ⟨j, A, A0, sobolev⟩ := Test.sobolev_le (Fin n) k
  obtain ⟨⟨D, D0, act⟩, l, C, C0, exponent⟩ := And.intro (Test.gauge_act_le (E := ℝ) g j) (Limit.Build.exists_exponent (NeZero.ne n) j)
  refine ⟨2 * A * D * C, by positivity, (eventually_ge_atTop l).mono fun o big c B B0 ⟨s, half⟩ f => ?_⟩
  have one (f : Test (Fin n) ℝ) : c.G f ≤ f.gauge o * (2 * A * D * C * B) := by
    obtain ⟨φ, size, eq⟩ := exponent f
    have le : (g • φ.val).sobolev k ≤ A * (D * (f.gauge o * C)) := by grw [sobolev, act, ← f.gauge_mono big, ← size]; gcongr; exact le_max_left ..
    grw [eq, show c.val φ = (g • c).G (g • φ).val by rw [Chain.smul_G, (g • φ).2, (g • φ).3, Chain.val_apply]; simp, ← (g • c).upto_add_mirror s, (half _ (g • φ).2).1,
      (half (g • φ).val.mirror ((Test.mirror_apply_zero _).trans (g • φ).3)).2, show (g • φ).val.gauge k ≤ _ from (max_le_iff.1 le).1,
      show (g • φ).val.mirror.gauge k ≤ _ from (max_le_iff.1 le).2]
    linarith
  exact abs_le'.2 ⟨one f, by simpa using one (-f)⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n]

theorem square_chainWeight [RankOne n] (c : Chain n) (m) : (square c).zp m = c.zp m ∧ (square c).mirror.zp m = c.mirror.zp m := ⟨Chain.smul_fibreWeight .., by
  obtain rfl | z := eq_or_ne m 0
  · simp [Chain.zp, Chain.anomaly, Chain.shrink]
  rw [square, Chain.zp, Horoball.mirror_anomaly _ (Nat.cast_ne_zero.2 z), absDet_squareFrame, one_mul, Chain.zp]⟩

set_option maxHeartbeats 600000 in
theorem eventually_node [RankOne n] (two : n = 2) : ∀ᶠ o in atTop, ∀ v (R : ℝ), ∃ C ≥ 0, ∀ ⦃c : Chain n⦄ ⦃m⦄, c.IsFixed → 0 < c.zFin v → 0 < c.fieldMirror.zFin v →
    |log (c.fieldMirror.zFin v / c.zFin v)| ≤ R → 0 < c.zp m → 0 < c.mirror.zp m → BoundsTestsByGauge o (C * (c.val (thetaUnit n 0) + c.zFin v + (c.zp m + c.mirror.zp m))) c := by
  obtain ⟨C, C0, all⟩ := exists_boundsTestsByGauge (squareFrame n)⁻¹ (exists_level n 0).choose
  obtain ⟨D, D0, level⟩ := (exists_level n 0).choose_spec
  refine all.mono fun o all v R => ?_
  obtain ⟨a, a0, low⟩ := (isCompact_Icc (a := -R) (b := R)).exists_forall_le' (decays_profile (d := n) 0).choose_spec.continuous.continuousOn fun σ _ => profile_pos two.le σ
  obtain ⟨A, single⟩ := (Wild.eventually_single n zero_le_one).exists
  obtain ⟨E, E1, l₁, l₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (288 / a)).and (eventually_ge_atTop (288 * (A * step v))))).exists
  refine ⟨C * (D * E), by positivity, fun c m fixed z z' near x y => ?_⟩
  obtain ⟨σ, ne⟩ := exists_graph fixed z z'
  have theta := hasSum_thetaUnit fixed (isFinite_of_graph fixed ne) 0
  have pos σ := mul_nonneg (graph_nonneg c σ) (profile_pos (d := n) two.le (σ - 0)).le
  have τ0 := theta.nonneg pos
  obtain ⟨W, s, sum, splits⟩ := exists_splits two fixed (isFinite_of_graph fixed ne) 0
  simp only [Nat.cast_zero, zero_add, neg_one_mul] at sum
  have bound : 288 * W ≤ E * (c.val (thetaUnit n 0) + c.zFin v + (c.zp m + c.mirror.zp m)) := by
    have top : graph c (log (c.fieldMirror.zFin v / c.zFin v)) ≤ c.val (thetaUnit n 0) / a :=
      (le_div_iff₀ a0).2 ((mul_le_mul_of_nonneg_left (by simpa using low _ (abs_le.1 near)) (graph_nonneg ..)).trans (le_hasSum theta _ fun σ _ => pos σ))
    have := graph_nonneg c (log (c.fieldMirror.zFin v / c.zFin v))
    grw [sub_le_iff_le_add.1 (le_of_abs_le (single fixed z z' sum (by simp))), exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)), top, ← x, ← y]
    linear_combination c.val (thetaUnit n 0) * l₁ + c.zFin v * l₂
  have half {b : Chain n} {s} (h : Splits 0 b s (288 * W)) (mem : b.zp m ∈ Ioc 0 (c.zp m + c.mirror.zp m)) φ z := level (h.mono bound) (by positivity) φ z
    ((anomaly_le mem.1 φ.level_ne_zero).trans (mul_le_mul (by simp) (by grw [← E1]; linarith [mem.2]) mem.1.le φ.level.cast_nonneg))
  rw [mul_assoc, mul_assoc]
  exact all (by positivity) (show Halves _ _ (square c) from ⟨s, fun φ z => ⟨half splits (by simp [square_chainWeight, x, y.le]) φ z, half splits.mirror (by simp [square_chainWeight, y, x.le]) φ z⟩⟩)

theorem eventually_pole (two : fdeg n = 2) (K : Complexify (base n) 1) : ∃ C ≥ 0, ∀ᶠ o in atTop, ∀ ⦃P : Type⦄ ⦃c : P → _⦄ ⦃V ψ M p⦄, Scales.IsPolar K c V ψ M → IsQuaternion (c p) → 0 < V p →
    letI m := C * ((c p).val (thetaUnit _ 0) + C * (c p).z); 0 ≤ m ∧ BoundsTestsByGauge o m (c p) := by
  have e : base n = 2 := two
  obtain ⟨⟨A, A0, all⟩, B, B0, blurred⟩ := And.intro (exists_boundsTestsByGauge (1 * ratGL (Tube.coords (base n)).mat)⁻¹ (base n + 4)) (exists_blurred K)
  obtain ⟨T, T0, theta⟩ := exists_isOrder_theta e
  obtain ⟨a, a0, low⟩ := (isCompact_Icc (a := -(1 / 5)) (b := 1 / 5)).exists_forall_le' (decays_profile (d := base n) 0).choose_spec.continuous.continuousOn fun σ _ => profile_pos e.le σ
  obtain ⟨C, l₁, l₂⟩ := exists_ge_ge (A * B / a) (a + 3 * T)
  have C0 := l₂.trans_lt' (by positivity : (0 : ℝ) < _)
  refine ⟨C, C0.le, all.mono fun o all P c V ψ M p h q on => ?_⟩
  have z := q.2.choose_spec.z_pos; have z' := h.meet z on; have D0 := depth_nonneg (c p)
  obtain ⟨x, lab, le, -⟩ := h.labels z z'
  obtain ⟨deep, ne⟩ := mul_ne_zero_iff.1 (le.trans_lt' (mul_pos (by simp) on)).ne'
  have short : Scales.height x ≤ ‖x.1 0 0‖ := not_lt.1 fun l => deep (by rw [lab.depth_eq, max_eq_right (div_le_one_of_le₀ l.le lab.pos.2.2.le), log_one, mul_zero])
  have x0 := lab.pos.2.2.trans_le short; have near := abs_le.1 (h.near _ ne)
  obtain ⟨lo, hi⟩ : 1 / 2 ≤ ‖x.1 0 0‖ ^ 2 ∧ 4⁻¹ ≤ (‖x.1 0 0‖ ^ 2)⁻¹ := by
    constructor <;> linarith [(lab.order short).2, log_le_sub_one_of_pos (pow_pos x0 2), one_sub_inv_le_log_of_pos (pow_pos x0 2)]
  obtain ⟨b, hb, rep⟩ := lab.blurred
  have main := blurred hb rep ⟨le_of_sq_le_sq (by linarith) x0.le, le_of_sq_le_sq (by linarith [(inv_le_inv₀ four_pos (pow_pos x0 2)).1 hi]) zero_le_two⟩ short
  rw [Tube.view_z, ← (lab.order short).1] at main
  have pole := (abs_le.1 ((theta 0 _ q.1).pole q)).1
  simp only [sub_zero, abs_zero, mul_zero, exp_zero, mul_one] at pole
  have big : a * ((c p).z + depth (c p)) ≤ (c p).val (thetaUnit _ 0) + C * (c p).z := by
    linear_combination pole + depth (c p) * low _ near + (c p).z * l₂ + 2 * T * ((c p).mirror.z * (lo + sq_nonneg (Scales.height x)) + lab.ratio)
  have final : A * (B * ((c p).z + depth (c p))) ≤ C * ((c p).val (thetaUnit _ 0) + C * (c p).z) := by grw [← big, ← l₁]; exact le_of_eq (by field_simp)
  exact ⟨le_trans (by positivity) final, (all (by positivity) main).mono final⟩

variable (n) in
def BoundsNodes (o : ℕ) : Prop := ∀ v (R : ℝ), ∃ C ≥ 0, ∀ ⦃c : Chain (base n)⦄ ⦃m⦄, c.IsFixed → 0 < c.zFin v → 0 < c.fieldMirror.zFin v → |log (c.fieldMirror.zFin v / c.zFin v)| ≤ R →
  0 < c.zp m → 0 < c.mirror.zp m → BoundsTestsByGauge o (C * (c.val (thetaUnit _ 0) + c.zFin v + (c.zp m + c.mirror.zp m))) c

def BoundsPole (K : Complexify (base n) 1) (o : ℕ) : Prop := ∃ C, ∀ ⦃P : Type⦄ ⦃c : P → _⦄ ⦃V ψ M p⦄, Scales.IsPolar K c V ψ M → IsQuaternion (c p) → 0 < V p →
  letI m := C * ((c p).val (thetaUnit _ 0) + C * (c p).z); 0 ≤ m ∧ BoundsTestsByGauge o m (c p)

structure Bounds (K : Complexify (base n) 1) (o : ℕ) : Prop where
  nodes : BoundsNodes n o
  pole : BoundsPole K o
  move (g : GL (Fin (base n)) 𝔸) : ∃ C ≥ 0, ∀ ⦃c : Chain (base n)⦄ ⦃m⦄, 0 ≤ m → BoundsTestsByGauge o m c → BoundsTestsByGauge o (C * m) (g • c)

theorem eventually_bounds (two : fdeg n = 2) (K : Complexify (base n) 1) : ∀ᶠ o in atTop, Bounds K o := by
  obtain ⟨⟨C, -, pole⟩, l, A, A0, mirror⟩ := And.intro (eventually_pole two K) (Test.gauge_mirror_le (Fin (base n)) 0)
  filter_upwards [eventually_node (n := base n) two, pole, eventually_ge_atTop l] with o node pole big
  refine ⟨node, ⟨C, pole⟩, fun g => ?_⟩
  obtain ⟨D, D0, act⟩ := Test.gauge_act_le (E := ℝ) g⁻¹ o
  have a := (g⁻¹ • Chain.origin (base n)).gauge_nonneg o; have b := (g⁻¹ • (Chain.origin (base n)).mirror).gauge_nonneg o
  refine ⟨_, add_nonneg (add_nonneg D0.le a) (mul_nonneg A0.le b), fun c m m0 h f => ?_⟩
  have := f.gauge_nonneg o
  grw [Chain.smul_G, abs_sub, abs_sub, abs_mul, abs_mul, h _, h _, h _, act, ← Test.mirror_apply_zero, ← norm_eq_abs, ← norm_eq_abs, f.norm_le_gauge o, f.mirror.norm_le_gauge 0, mirror,
    f.gauge_mono big]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Boxes
