import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.WithDensityFinite

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations Filter Topology MeasureTheory

variable {Z : Flow} {ι X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]

def IsGauge (d : Z → ℝ) : Prop := ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∃ C > 0, ∀ u, d u ≤ C * dist (q u) 1

def Smooth (f : Z → X) : Prop := ∃ d, IsGauge d ∧ ∀ ζ u, dist (f (ζ * u)) (f ζ) ≤ d u

theorem exists_fine_quotient {V : Set Z} (v : V ∈ 𝓝 1) :
    ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∃ δ > 0, ∀ u, dist (q u) 1 ≤ δ → u ∈ V := by
  obtain ⟨n, ρ, c, un, ker⟩ := Galois.exists_rep (G := Z.ker)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : Z.ker)) (interior_mem_nhds.2 v))
  obtain ⟨Z', l, q, k⟩ := exists_linear (Z := Z) (n := Fin n) ⟨(ρ.comp (Zeros.toKer Z)).codRestrict _ fun z =>
    Matrix.mem_unitaryGroup_iff.2 (by simp [un, ← map_mul]), (c.comp (Zeros.continuous_toKer Z)).subtype_mk _⟩ fun t => Subtype.ext (show ρ _ = 1 by simp)
  have : (q '' (interior V)ᶜ)ᶜ ∈ 𝓝 1 := (q.isProperMap.isClosedMap _ isOpen_interior.isClosed_compl).compl_mem_nhds fun ⟨z, m, e⟩ => by
    obtain ⟨p, e⟩ := (k z).1 e
    exact m (ker ⟨z, p⟩ (by rw [← Zeros.toKer_coe Z ⟨z, p⟩]; exact congrArg Subtype.val e))
  obtain ⟨δ, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
  exact ⟨Z', l, q, δ, p, fun u m => interior_subset (by_contra fun n => h m ⟨u, n, rfl⟩)⟩

theorem exists_gauge [Finite ι] {d : ι → Z → ℝ} (h : ∀ i, IsGauge (d i)) : ∃ e, IsGauge e ∧ ∀ i, d i ≤ e := by
  choose Y _ r K k h using h
  obtain ⟨Z', l, q, δ, p, s⟩ := exists_fine_quotient (Z := Z) (eventually_all.2 fun i =>
    ((map_continuous (r i)).tendsto' 1 1 (map_one _)).eventually_mem (Metric.closedBall_mem_nhds _ (inv_pos.2 two_pos)))
  have bound (i) : ∃ C, ∀ u, dist (r i u) 1 ≤ C * dist (q u) 1 := by
    obtain ⟨M, m, b⟩ := (Y i).isCompact_ker.isBounded.subset_closedBall_lt 0 1
    refine ⟨max (2 / δ) (1 + M / δ), fun u => ?_⟩
    obtain le | le := le_total (dist (q u) 1) δ
    · grw [← le_max_left]
      exact Cells.dist_le_of_pow p dist_nonneg le fun n a => by
        simpa using s (u ^ n) (by rw [map_pow]; exact (Cells.dist_pow_le ..).trans a) i
    · have a := (Y i).dist_mul_mul_le ((Y i).real ((Y i).pos (r i u))) ((Y i).phase (r i u)) 1 1
      rw [Flow.real_mul_phase, mul_one, Cells.dist_real_one, Flow.Hom.pos_map] at a
      have c : |Z.pos u| ≤ dist (q u) 1 := by simpa using Z'.abs_pos_sub_le (q u) 1
      grw [← le_max_right, a, c, Metric.mem_closedBall.1 (b ((Y i).pos_phase _)), one_add_mul, add_le_add_iff_left, ← le, div_mul_cancel₀ _ p.ne']
  choose C c using bound
  obtain ⟨A, a, b⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (K i * C i))).exists
  refine ⟨_, ⟨Z', l, q, A, a, fun _ => le_rfl⟩, fun i u => ?_⟩
  have := k i
  dsimp only
  grw [h, c, ← b i, mul_assoc]

theorem IsGauge.const_mul {d : Z → ℝ} (h : IsGauge d) {K : ℝ} (k : 0 ≤ K) : IsGauge fun u => K * d u :=
  let ⟨Z', l, q, C, c, h⟩ := h
  ⟨Z', l, q, (K + 1) * C, by positivity, fun u => by dsimp only; grw [h, mul_assoc]; gcongr; simp⟩

theorem smooth_pos : Smooth Z.pos :=
  let ⟨Z', l, q, _⟩ := exists_fine_quotient (Z := Z) univ_mem
  ⟨_, ⟨Z', l, q, 1, one_pos, fun _ => le_rfl⟩, fun ζ u => by simpa using Z'.abs_pos_sub_le (q u) 1⟩

namespace Smooth
variable {f : Z → X} {g : Z → Y}

theorem map (h : Smooth f) {F : X → Y} {K} (l : LipschitzWith K F) : Smooth fun ζ => F (f ζ) :=
  let ⟨_, d, h⟩ := h; ⟨_, d.const_mul K.2, fun ζ u => l.dist_le_mul_of_le (h ζ u)⟩

theorem const (x : X) : Smooth fun _ : Z => x := smooth_pos.map (.const x)

theorem continuous (h : Smooth f) : Continuous f := by
  obtain ⟨d, ⟨Z', _, q, C, -, k⟩, h⟩ := h
  refine continuous_iff_continuousAt.2 fun ζ => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun z => C * dist (q (ζ⁻¹ * z)) 1)
    (fun _ => dist_nonneg) (fun z => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  simpa using (h ζ (ζ⁻¹ * z)).trans (k _)

theorem prod (h : Smooth f) (k : Smooth g) : Smooth fun ζ => (f ζ, g ζ) := by
  obtain ⟨d, a, h⟩ := h
  obtain ⟨d', b, k⟩ := k
  obtain ⟨e, c, l⟩ := exists_gauge (d := ![d, d']) (Fin.forall_fin_two.2 ⟨a, b⟩)
  exact ⟨e, c, fun ζ u => max_le ((h ζ u).trans (l 0 u)) ((k ζ u).trans (l 1 u))⟩

theorem pi [Fintype ι] {f : ι → Z → X} (h : ∀ i, Smooth (f i)) : Smooth fun ζ i => f i ζ := by
  choose d a h using h
  obtain ⟨e, ⟨Z', l, q, C, c, k⟩, b⟩ := exists_gauge a
  exact ⟨_, ⟨Z', l, q, C, c, fun _ => le_rfl⟩, fun ζ u => (dist_pi_le_iff (by positivity)).2 fun i => (h i ζ u).trans ((b i u).trans (k u))⟩

theorem add {f g : Z → ℝ} (h : Smooth f) (k : Smooth g) : Smooth fun ζ => f ζ + g ζ := (h.prod k).map (LipschitzWith.prod_fst.add .prod_snd)
theorem const_mul {f : Z → ℝ} (h : Smooth f) (a : ℝ) : Smooth fun ζ => a * f ζ := h.map (lipschitzWith_smul a)

theorem sum {f : ι → Z → ℝ} (h : ∀ i, Smooth (f i)) (s : Finset ι) : Smooth fun ζ => ∑ i ∈ s, f i ζ :=
  s.sum_fn f ▸ s.sum_induction f Smooth (fun _ _ => add) (const 0) fun i _ => h i

end Smooth

theorem exists_smooth_near {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) {ε : ℝ} (e : 0 < ε) : ∃ g, Smooth g ∧ ∀ ζ, |g ζ - f ζ| ≤ ε := by
  obtain ⟨M, m, b⟩ := (k.isCompact_range c).isBounded.exists_pos_norm_le
  replace b (ζ) := abs_le.1 (b _ ⟨ζ, rfl⟩)
  obtain ⟨r, p, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) ε e
  obtain ⟨Z', l, q, δ, d, s⟩ := exists_fine_quotient (Metric.ball_mem_nhds (1 : Z) p)
  have low (ζ u) : f ζ - ε ≤ f (ζ * u) + 2 * M / δ * dist (q u) 1 := by
    obtain le | le := le_total (dist (q u) 1) δ
    · have : 0 ≤ 2 * M / δ * dist (q u) 1 := by positivity
      linarith [(abs_lt.1 (near ((Cells.dist_mul_self ζ u).trans_lt (s u le)))).1]
    · grw [← le, div_mul_cancel₀ _ d.ne']
      linarith [(b ζ).2, (b (ζ * u)).1]
  let g (ζ) := ⨅ u, f (ζ * u) + 2 * M / δ * dist (q u) 1
  have le (ζ u) : g ζ ≤ f (ζ * u) + 2 * M / δ * dist (q u) 1 := ciInf_le ⟨_, Set.forall_mem_range.2 (low ζ)⟩ u
  have step (ζ u) : g ζ - 2 * M / δ * dist (q u) 1 ≤ g (ζ * u) := le_ciInf fun v => by
    have := Z'.dist_mul_mul_le (q u) (q v) 1 1
    rw [mul_one] at this
    grw [le ζ (u * v), map_mul, this, mul_assoc]
    linarith
  refine ⟨g, ⟨_, ⟨Z', l, q, 2 * M / δ, by positivity, fun _ => le_rfl⟩, fun ζ u => abs_le.2 ⟨by linarith [step ζ u], ?_⟩⟩, fun ζ => abs_le.2 ⟨?_, ?_⟩⟩
  · have := step (ζ * u) u⁻¹
    rw [mul_inv_cancel_right, map_inv, ← dist_inv_inv, inv_inv, inv_one] at this
    linarith
  · linarith [show _ ≤ g ζ from le_ciInf (low ζ)]
  · linarith [show g ζ ≤ f ζ by simpa using le ζ 1]

theorem exists_smooth_tendsto_real {f : Z → ℝ} (m : Measurable f) {C} (b : ∀ ζ, |f ζ| ≤ C) :
    ∃ g : ℕ → Z → ℝ, (∀ n, Smooth (g n)) ∧ ∀ᵐ ζ, Tendsto (g · ζ) atTop (𝓝 (f ζ)) := by
  have i : MemLp f 1 (volume : Measure Z).toFinite := .of_bound m.aestronglyMeasurable C (.of_forall b)
  choose g k l c j using fun n : ℕ => i.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top (ε := (n : ENNReal)⁻¹) (by simp)
  obtain ⟨e, -, t⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (tendsto_nhds_bot_mono'
    ENNReal.tendsto_inv_nat_nhds_zero fun n => (eLpNorm_sub_comm ..).trans_le (l n))).exists_seq_tendsto_ae
  choose h s near using fun n => exists_smooth_near (c (e n)) (k (e n)) (Nat.one_div_pos_of_nat (n := n))
  refine ⟨h, s, ?_⟩
  filter_upwards [(absolutelyContinuous_toFinite volume).ae_le t] with ζ t
  exact t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (near n ζ)) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem exists_smooth_tendsto {f : Z → UnitAddCircle} (m : Measurable f) :
    ∃ g : ℕ → Z → UnitAddCircle, (∀ n, Smooth (g n)) ∧ ∀ᵐ ζ, Tendsto (g · ζ) atTop (𝓝 (f ζ)) := by
  let E := AddCircle.measurableEquivIco 1 0
  obtain ⟨g, s, t⟩ := exists_smooth_tendsto_real (f := fun ζ => E (f ζ)) (C := 0 + 1) (by fun_prop) fun ζ =>
    (abs_of_nonneg (E _).2.1).trans_le (E _).2.2.le
  have l : LipschitzWith 1 ((↑) : ℝ → UnitAddCircle) := .mk_one fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact QuotientAddGroup.norm_mk_le_norm (m := x - y)
  exact ⟨_, fun n => (s n).map l, t.mono fun ζ t => (l.continuous.tendsto' _ _ (E.symm_apply_apply (f ζ))).comp t⟩

theorem exists_smooth_one {K U : Set Z} (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ f : Z → ℝ, Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ (∀ ζ ∈ K, f ζ = 1) ∧ ∀ ζ, f ζ ∈ Set.Icc 0 1 := by
  obtain ⟨f, one, c, u, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o s
  obtain ⟨g, h, near⟩ := exists_smooth_near f.continuous c (ε := 1 / 3) (by simp)
  have : tsupport (fun ζ => min (max (3 * g ζ + -1) 0) 1) ⊆ tsupport f := closure_mono fun ζ n e => n (by have := near ζ; grind)
  refine ⟨_, ((h.const_mul 3).add (.const (-1))).map ((LipschitzWith.id.max_const 0).min_const 1), c.of_isClosed_subset isClosed_closure this,
    this.trans u, fun ζ m => ?_, by simp⟩
  have : f ζ = 1 := one m
  have := near ζ
  grind

structure IsRegion (κ : Z → ℝ) : Prop where
  smooth : Smooth κ
  compact : HasCompactSupport κ
  nonneg (ζ) : 0 ≤ κ ζ
  integral : ∫ ζ, κ ζ = 1

theorem exists_region_between {K U : Set Z} (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) (p : volume K ≠ 0) :
    ∃ κ, IsRegion κ ∧ tsupport κ ⊆ U ∧ ∀ ζ, κ ζ ≤ (volume.real K)⁻¹ := by
  obtain ⟨f, h, c, u, one, b⟩ := exists_smooth_one k o s
  replace p : 0 < volume.real K := ENNReal.toReal_pos p k.measure_ne_top
  have l : volume.real K ≤ ∫ ζ, f ζ := by
    simpa [setIntegral_congr_fun k.measurableSet one] using
      setIntegral_le_integral (μ := volume) (s := K) (h.continuous.integrable_of_hasCompactSupport c) (.of_forall fun ζ => (b ζ).1)
  have := p.trans_le l
  exact ⟨_, ⟨h.const_mul (∫ ζ, f ζ)⁻¹, c.mul_left, fun ζ => mul_nonneg (by positivity) (b ζ).1, by rw [integral_const_mul, inv_mul_cancel₀ this.ne']⟩,
    tsupport_mul_subset_right.trans u, fun ζ => (mul_le_of_le_one_right (by positivity) (b ζ).2).trans (inv_anti₀ p l)⟩

theorem exists_region_subset {S : Set Z} {z} (m : S ∈ 𝓝 z) : ∃ κ, IsRegion κ ∧ tsupport κ ⊆ S :=
  let ⟨_, n, s, k⟩ := local_compact_nhds (interior_mem_nhds.2 m)
  let ⟨κ, h, u, _⟩ := exists_region_between k isOpen_interior s (Measure.measure_pos_of_mem_nhds volume n).ne'
  ⟨κ, h, u.trans interior_subset⟩

end FiniteCoverTheory.Rigid
