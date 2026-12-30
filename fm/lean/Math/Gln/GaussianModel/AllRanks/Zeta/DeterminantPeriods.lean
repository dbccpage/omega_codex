import Gln.GaussianModel.AllRanks.Zeta.FunctionalEquation
import Mathlib.Probability.IdentDistrib

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open ProbabilityTheory (IdentDistrib)
open Grand.Zeta (Fast moment)
open Module (finrank)

variable {n a : ℕ} {E : Type} [Field E] [NumberField E] {F : Mat n n E → ℂ} {f H H' : GA n E → ℂ} {z : ℂ}

theorem identDistrib {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {u : X → ℂ} {v : Y → ℂ} (p : Measurable u) (q : Measurable v)
    (h : ∀ φ : ℂ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (u x) ∂μ = ∫⁻ y, φ (v y) ∂ν) : IdentDistrib u v μ ν :=
  ⟨p.aemeasurable, q.aemeasurable, Measure.ext_of_lintegral _ fun φ m => by rw [lintegral_map m p, lintegral_map m q, h φ m]⟩

def ray (u : ℝ) : GA n E := scale (u / (n * finrank ℚ E))

def flatten (g : GA n E) : GA n E := ray (detPos g) * g

variable (n E) in
def unit : Measure (GA n E) := ((vol n E).restrict (detPos ⁻¹' Set.Icc 0 1)).map flatten

def period (f H : GA n E → ℂ) (u : ℝ) : ℂ := ∫ g, f (ray u * g) * H (ray u * g) ∂unit n E

structure Mild (H : GA n E → ℂ) : Prop where
  continuous : Continuous H
  left (γ g) : H (global γ * g) = H g
  bound (T : ℝ) : ∃ K : ℕ, ∃ C ≥ 0, ∀ g, |detPos g| ≤ T → ‖H g‖ ≤ C * height g ^ K

theorem ray_add (u v : ℝ) : (ray (u + v) : GA n E) = ray u * ray v := by simp only [ray, add_div, scale_add]
theorem ray_comm (u) (g : GA n E) : Commute (ray u) g := commute_scale ..
@[simp] theorem dual_ray (u) : dual (ray u : GA n E) = ray (-u) := by simp [ray, neg_div]
@[simp] theorem height_ray_mul (u) (g : GA n E) : height (ray u * g) = height g := height_scale_mul ..
@[fun_prop] theorem continuous_ray : Continuous (ray (n := n) (E := E)) := continuous_scale.comp (continuous_id.div_const _)
@[fun_prop] theorem continuous_flatten : Continuous (flatten (n := n) (E := E)) := (continuous_ray.comp continuous_detPos).mul continuous_id
theorem measurable_ray_mul : Measurable fun p : ℝ × GA n E => ray p.1 * p.2 := (continuous_ray.measurable.comp measurable_fst).mul measurable_snd
theorem flatten_global (γ) (g : GA n E) : flatten (global γ * g) = global γ * flatten g := by simp [flatten, (ray_comm _ (global γ)).left_comm]

instance : IsFiniteMeasure (unit n E) :=
  have : IsFiniteMeasure ((vol n E).restrict (detPos ⁻¹' Set.Icc 0 1)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (vol_slab_lt_top 1).ne (measure_mono fun _ m => (abs_of_nonneg m.1).trans_le m.2))
  Measure.isFiniteMeasure_map ..

theorem norm_le_of_enorm {x : ℂ} {C : ℝ} (p : 0 ≤ C) (h : ‖x‖ₑ ≤ .ofReal C) : ‖x‖ ≤ C := (ENNReal.ofReal_le_ofReal_iff p).1 (by rwa [ofReal_norm])

theorem le_of_decay {x y : ℂ} {A C h : ℝ} (p : 0 ≤ C) (a : h * ‖x‖ ≤ A) (b : ‖y‖ ≤ C * h) : ‖x * y‖ ≤ C * A := by
  grw [norm_mul, b, ← a]; apply le_of_eq; ring

variable (n E) in
theorem exp_depth_le : ∃ B ≥ 0, ∀ g : GA n E, exp (Edge.depth g) ≤ B * height g := by
  obtain ⟨C, c, h⟩ := Edge.depth_spec n E
  obtain ⟨B, b⟩ := height_siegel c
  refine ⟨|B|, abs_nonneg _, fun g => ?_⟩
  obtain ⟨γ, t, -, e, k, m, rfl⟩ := h g
  rw [e, mul_assoc, height_global_mul]
  exact (b t k m).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (height_pos _).le)

variable [NeZero n]

@[simp] theorem detPos_ray (u) : detPos (ray u : GA n E) = -u := by
  have := NeZero.pos n; have := Module.finrank_pos (R := ℚ) (M := E)
  rw [ray, detPos_scale]; push_cast; field_simp
@[simp] theorem detPos_flatten (g : GA n E) : detPos (flatten g) = 0 := by simp [flatten]
theorem flatten_ray_mul (u) {g : GA n E} (e : detPos g = 0) : flatten (ray u * g) = g := by rw [flatten, ← mul_assoc, ← ray_add]; simp [e]; simp [ray]

theorem ae_unit : ∀ᵐ g ∂unit n E, detPos g = 0 :=
  (ae_map_iff continuous_flatten.measurable.aemeasurable (isClosed_eq continuous_detPos continuous_const).measurableSet).2 (.of_forall detPos_flatten)

theorem lintegral_unit {φ : GA n E → ℝ≥0∞} (m : Measurable φ) (left : ∀ γ g, φ (global γ * g) = φ g) :
    ∫⁻ u, ∫⁻ g, φ (ray u * g) ∂unit n E = ∫⁻ g, φ g ∂vol n E := by
  let χ : ℝ → ℝ≥0∞ := (Set.Icc 0 1).indicator 1
  have k : Measurable χ := measurable_const.indicator measurableSet_Icc
  have d := (continuous_detPos (n := n) (E := E)).measurable
  have r : Measurable fun p : ℝ × GA n E => φ (ray p.1 * p.2) := m.comp measurable_ray_mul
  rw [lintegral_lintegral_swap r.aemeasurable, unit, lintegral_map r.lintegral_prod_left' continuous_flatten.measurable, ← lintegral_indicator (d measurableSet_Icc)]
  calc _ = ∫⁻ g, (∫⁻ u, χ (detPos g) * φ (ray u * g)) ∂vol n E := lintegral_congr fun g => by
        simp only [flatten, ← mul_assoc, ← ray_add, χ, Set.indicator, Set.mem_preimage]
        split_ifs <;> simp [lintegral_add_right_eq_self fun u => φ (ray u * g)]
    _ = ∫⁻ u, ∫⁻ g, χ (detPos g + u) * φ g ∂vol n E := by
        rw [← lintegral_lintegral_swap (by exact (((k.comp d).comp measurable_snd).mul r).aemeasurable)]
        refine lintegral_congr fun u => .trans ?_ (lintegral_vol_mul (by simp [left]) (ray u))
        simp [(ray_comm u _).eq]
    _ = _ := by
        rw [lintegral_lintegral_swap (by exact ((k.comp ((d.comp measurable_snd).add measurable_fst)).mul (m.comp measurable_snd)).aemeasurable)]
        refine lintegral_congr fun g => ?_
        rw [lintegral_add_left_eq_self (χ · * φ g), lintegral_mul_const _ k, lintegral_indicator_one measurableSet_Icc]; simp

theorem integral_unit (m : Measurable H) (left : ∀ γ g, H (global γ * g) = H g) (i : Integrable H (vol n E)) :
    ∫ u, ∫ g, H (ray u * g) ∂unit n E = ∫ g, H g ∂vol n E := by
  have := identDistrib (μ := volume.prod (unit n E)) (ν := vol n E) (m.comp measurable_ray_mul) m fun φ k =>
    (lintegral_prod _ (k.comp (m.comp measurable_ray_mul)).aemeasurable).trans (lintegral_unit (k.comp m) (by simp [left]))
  exact (integral_prod _ (this.integrable_iff.2 i)).symm.trans this.integral_eq

theorem integral_unit_dual (m : Measurable H) (left : ∀ γ g, H (global γ * g) = H g) : ∫ g, H (dual g) ∂unit n E = ∫ g, H g ∂unit n E := by
  let χ : ℝ → ℝ≥0∞ := (Metric.closedBall 0 2⁻¹).indicator 1
  have k : Measurable χ := measurable_const.indicator measurableSet_closedBall
  have even (u) : χ (-u) = χ u := by simp [χ, Set.indicator]
  have key {φ : GA n E → ℝ≥0∞} (m : Measurable φ) (left : ∀ γ g, φ (global γ * g) = φ g) : ∫⁻ g, φ g ∂unit n E = ∫⁻ g, χ (detPos g) * φ (flatten g) ∂vol n E := by
    rw [← lintegral_unit (by exact (k.comp continuous_detPos.measurable).mul (m.comp continuous_flatten.measurable)) (by simp [flatten_global, left]),
      lintegral_congr fun u => lintegral_congr_ae (g := (χ u * φ ·)) (ae_unit.mono fun g e => by simp [flatten_ray_mul, e, even])]
    simp only [lintegral_const_mul _ m, lintegral_mul_const _ k]
    rw [lintegral_indicator_one measurableSet_closedBall]; simp
  have d := m.comp preserving_dual.measurable
  refine (identDistrib d m fun φ p => ?_).integral_eq
  refine (key (p.comp d) (by simp [dual_global, left])).trans (.trans ?_ (key (p.comp m) (by simp [left])).symm)
  refine .trans ?_ (lintegral_vol_dual (by simp [flatten_global, left]))
  simp [flatten, even]

theorem integral_period (c : IsCusp f) (m : Mild H) {η : ℝ → ℂ} (k : Measurable η) (p : Edge.Pairs (fun g => η (detPos g) * f g) H z) :
    ∫ u, η (-u) * period f H u = z := by
  rw [← p.eq, ← integral_unit (by exact ((k.comp continuous_detPos.measurable).mul c.1.measurable).mul m.1.measurable) (by simp [c.left, m.left]) p.1]
  simp only [period, ← integral_const_mul]
  exact congrArg _ (funext fun u => integral_congr_ae (ae_unit.mono fun g e => by simp [e, mul_assoc]))

theorem Mild.bounded (m : Mild H) (d : Decays f) (T : ℝ) : ∃ C, ∀ u, |u| ≤ T → ∀ᵐ g ∂unit n E, ‖f (ray u * g) * H (ray u * g)‖ ≤ C :=
  have ⟨K, C, p, h⟩ := m.bound T; have ⟨A, d⟩ := d K
  ⟨C * A, fun u l => ae_unit.mono fun g e => le_of_decay p (d _) (h _ (by simpa [e]))⟩

theorem continuous_period (c : IsCusp f) (d : Decays f) (m : Mild H) : Continuous (period f H) := continuous_iff_continuousAt.2 fun u =>
  have ⟨C, h⟩ := m.bounded d (|u| + 1)
  continuousAt_of_dominated (.of_forall fun _ => ((c.1.mul m.1).comp (continuous_const_mul _)).aestronglyMeasurable)
    (((continuous_abs.tendsto u).eventually_le_const (lt_add_one _)).mono h) (integrable_const C)
    (.of_forall fun _ => ((c.1.mul m.1).comp (continuous_ray.mul continuous_const)).continuousAt)

theorem period_eq (c : IsCusp f) (d : Decays f) (m : Mild H) (m' : Mild H') (h : ∀ φ, Edge.IsTame φ → ∃ z, Edge.Pairs φ H z ∧ Edge.Pairs φ H' z) :
    period f H = period f H' := by
  have p := continuous_period c d m
  have q := continuous_period c d m'
  refine sub_eq_zero.1 (((p.sub q).ae_eq_iff_eq volume continuous_zero).1 (ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' (p.sub q).locallyIntegrable fun s o => ?_))
  have k : Measurable ((-s).indicator (1 : ℝ → ℂ)) := measurable_const.indicator o.neg.measurableSet
  obtain ⟨z, a, b⟩ := h _ (isTame c d k ⟨1, fun u => (norm_indicator_le_norm_self ..).trans (by simp)⟩ (.intro o.neg fun _ h => Set.indicator_of_notMem h _))
  have e (P : ℝ → ℂ) : ∫ u in s, P u = ∫ u, (-s).indicator 1 (-u) * P u := by rw [← integral_indicator o.measurableSet]; simp [Set.indicator]
  rw [integral_sub' (p.continuousOn.integrableOn_compact o) (q.continuousOn.integrableOn_compact o), e, e, integral_period c m k a, integral_period c m' k b, sub_self]

theorem tsum_le_height {Φ : Mat a n E → ℂ} (r : IsRapid Φ) (T : ℝ) : ∃ K : ℕ, ∃ C ≥ 0, ∀ g : GA n E, |detPos g| ≤ T →
    ∑' t : Matrix (Fin a) (Fin n) E, ‖Φ (rationalMatrix t * g.1)‖ₑ ≤ .ofReal (C * height g ^ K) := by
  obtain ⟨k, K, h⟩ : ∃ k : ℕ, ∃ K, ∀ g h, Edge.mass Φ g h ≤ .ofReal (exp (K + k * (Edge.depth g + Edge.depth h + Edge.size g - Edge.size h))) := ⟨_, r.mass_le_nat le_rfl⟩
  obtain ⟨B, p, b⟩ := exp_depth_le n E
  refine ⟨k, ‖Φ 0‖ + exp (K + k * (Edge.depth (1 : GA a E) + T / (finrank ℚ E * n))) * B ^ k, by positivity, fun g l => ?_⟩
  have o := one_le_height g
  rw [ENNReal.tsum_eq_add_tsum_ite 0, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (le_trans (ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp) ((h 1 g).trans (ENNReal.ofReal_le_ofReal ?_)))
  · simpa using ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg (Φ 0)) (one_le_pow₀ (n := k) o))
  · grw [mul_assoc, ← mul_pow, ← b, ← Real.exp_nat_mul, ← Real.exp_add, ← (abs_le.1 l).2]
    apply le_of_eq; simp [Edge.size]; ring

theorem mild_thetaSum {Φ : Mat a n E → ℂ} (r : IsRapid Φ) : Mild (thetaSum Φ) where
  continuous := by simpa only [Function.comp_def, ← thetaSum_eq] using r.continuous_theta.comp (Continuous.prodMk_right 1)
  left := thetaSum_global Φ
  bound T := have ⟨K, C, p, h⟩ := tsum_le_height r T
    ⟨K, C, p, fun g l => norm_le_of_enorm (by have := height_pos g; positivity) (enorm_tsum_le_tsum_enorm.trans (h g l))⟩

def regular (F : Mat n n E → ℂ) (g : GA n E) : ℂ := ∑' δ, F (global δ * g).1

theorem mild_regular (r : IsRapid F) : Mild (regular F) where
  continuous := continuous_iff_continuousAt.2 fun g => by
    obtain ⟨C, c, m⟩ := exists_compact_mem_nhds g
    obtain ⟨b, s, l⟩ := r.dominated (isCompact_singleton (x := 1)) c
    exact (continuousOn_tsum (fun δ => (r.continuous.comp (Units.continuous_val.comp (continuous_const_mul (global δ)))).continuousOn)
      (s.comp_injective Units.val_injective) fun δ g m => by simpa [Edge.rationalMatrix_val] using l δ.1 1 rfl g m).continuousAt m
  left γ g := by simpa only [Equiv.coe_mulRight, map_mul, mul_assoc] using! (Equiv.mulRight γ).tsum_eq fun δ => F (global δ * g).1
  bound T := have ⟨K, C, p, h⟩ := tsum_le_height r T
    ⟨K, C, p, fun g l => norm_le_of_enorm (by have := height_pos g; positivity) <| enorm_tsum_le_tsum_enorm.trans <|
      (ENNReal.tsum_comp_le_tsum_of_injective Units.val_injective fun t : Matrix (Fin n) (Fin n) E => ‖F (rationalMatrix t * g.1)‖ₑ).trans (h g l)⟩

theorem period_tilde (h : IsBruhat F) (c : IsCusp f) (u : ℝ) :
    period f (thetaSum F) u = Complex.exp (-n * u) * period (fun g => f (dual g)) (thetaSum (tilde F)) (-u) := by
  have m := mild_thetaSum (bruhat_tilde h).rapid
  rw [period, period, ← integral_unit_dual (H := fun g => f (dual (ray (-u) * g)) * thetaSum (tilde F) (ray (-u) * g))
    ((c.dual.1.mul m.1).comp (continuous_const_mul _)).measurable fun γ g => by rw [(ray_comm ..).left_comm, m.left, c.dual.left], ← integral_const_mul]
  refine integral_congr_ae (ae_unit.mono fun g e => ?_)
  simp [thetaSum_tilde h, power, e, mul_left_comm]

variable (two : 2 ≤ n) (c : IsCusp f) (d : Decays f)
include two c d

theorem period_regular (r : IsRapid F) : period f (thetaSum F) = period f (regular F) := period_eq c d (mild_thetaSum r) (mild_regular r) fun _ t =>
  ⟨_, t.pairs_theta two r, .unfold t.1 (r.continuous.comp Units.continuous_val).measurable (t.lt_top r)⟩

theorem period_le_of_le {σ : ℝ} (l : σ ≤ -n) : ∃ k, ∃ B ≥ 0, ∀ N ≠ 0, ∀ C ≥ 0, ∀ F : Mat n n E → ℂ, IsRapid F → (∀ X, ‖F X‖ ≤ C * major N k X) →
    ∀ u, ‖period f (thetaSum F) u‖ ≤ B * N ^ (n * n * k) * C * exp (σ * u) := by
  obtain ⟨k, B, p, h⟩ := tsum_major n E (le_neg.1 l)
  obtain ⟨A, a⟩ := c.bounded
  have := (norm_nonneg _).trans (a 1)
  refine ⟨k, A * B * (unit n E).real .univ, by positivity, fun N ne C q F r b u => ?_⟩
  rw [period_regular two c d r]
  refine (norm_integral_le_of_norm_le_const (C := A * (C * (N ^ (n * n * k) * B * exp (σ * u)))) (ae_unit.mono fun g e => ?_)).trans_eq (by ring)
  refine norm_mul_le_of_le (a _) (norm_le_of_enorm (by positivity) (enorm_tsum_le_tsum_enorm.trans ?_))
  have := h N ne (ray u * g)
  rw [detPos_mul, detPos_ray, e, add_zero, neg_mul_neg] at this
  grw [ENNReal.ofReal_mul q, ← this, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun δ => by grw [← ofReal_norm, b, ENNReal.ofReal_mul q]

theorem period_le (σ : ℝ) : ∃ k, ∃ B ≥ 0, ∀ N ≠ 0, ∀ {C} {F : Mat n n E → ℂ}, IsBruhat F → Under N k C F →
    ∀ u, ‖period f (thetaSum F) u‖ ≤ B * N ^ (n * n * k) * C * exp (σ * u) := by
  obtain ⟨k, A, p, a⟩ := period_le_of_le two c d (min_le_right σ _)
  obtain ⟨l, B, q, b⟩ := period_le_of_le two c.dual d.dual (min_le_right (-n - σ) _)
  refine ⟨max k l, max A B, by positivity, fun N ne C F h un u => ?_⟩
  have := un.nonneg
  have : (1 : ℝ) ≤ N := mod_cast ne.bot_lt
  obtain s | s := le_total 0 u
  · grw [a N ne C un.1 F h.rapid fun X => by grw [un.direct, major_mono (le_max_left k l)]]; gcongr <;> simp
  · grw [period_tilde h c, norm_mul, b N ne C un.1 _ (bruhat_tilde h).rapid fun X => by grw [un.dual, major_mono (le_max_right k l)]]
    rw [mul_left_comm, Complex.norm_exp, ← Real.exp_add]
    gcongr ?_ * _ ^ (_ * ?_) * _ * exp ?_ <;> simp; nlinarith [min_le_left (-n - σ) (-n)]

theorem fast_period (h : IsBruhat F) : Fast (period f (thetaSum F)) :=
  Zeta.fast_of_le (continuous_period c d (mild_thetaSum h.rapid)).aestronglyMeasurable fun σ =>
    have ⟨N, ne, u⟩ := exists_under h; have ⟨k, _, _, l⟩ := period_le two c d σ; have ⟨_, u⟩ := u k; ⟨_, l N ne h u⟩

theorem zeta_eq_moment (h : IsBruhat F) : zeta F f = moment (period f (thetaSum F)) 0 := by
  refine eq_of_large (σ := n) (differentiable_zeta h c.1 c.2) ((fast_period two c d h).differentiable 0) fun z l => ?_
  have m := (h.rapid.continuous.comp (Units.continuous_val (M := Mat n n E))).measurable
  have p := Edge.Pairs.unfold (Edge.IsCusp.power ⟨c.1.measurable, c.left, c.cuspidal⟩ z) m <| lt_of_eq_of_lt (by
    rw [← RamanujanBound.Change.lintegral_unfold (by exact (((continuous_power z).measurable.mul m).mul c.1.measurable).enorm)]
    simp [← ENNReal.tsum_mul_left, power_mul, c.left, mul_right_comm]) (c.integrable (integrable_power h.rapid l) measurable_id).2
  rw [zeta_eq two h c l, period_regular two c d h.rapid]
  simpa [moment, mul_right_comm] using (integral_period (η := fun u => Complex.exp (-z * u)) c (mild_regular h.rapid) (by fun_prop) p).symm

end Grand.Jacquet
