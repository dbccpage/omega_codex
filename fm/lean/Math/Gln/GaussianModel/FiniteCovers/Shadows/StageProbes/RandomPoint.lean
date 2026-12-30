import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

namespace FiniteCoverTheory.Shadows.Low
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped symmDiff
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z} {A : Set Z → Set X} {U U' : Set Z} {ζ : X → Z}

structure Events (μ : Measure X) (A : Set Z → Set X) : Prop where
  measurable (U : Set Z) : MeasurableSet (A U)
  inter {U U' : Set Z} : MeasurableSet U → MeasurableSet U' → ∀ᵐ v ∂μ, v ∈ A (U ∩ U') ↔ v ∈ A U ∧ v ∈ A U'
  compl {U : Set Z} : MeasurableSet U → ∀ᵐ v ∂μ, v ∈ A Uᶜ ↔ v ∉ A U

theorem Events.meets (h : Events μ A) (m : MeasurableSet U) (m' : MeasurableSet U') : ∀ᵐ v ∂μ, v ∈ A U → v ∈ A U' → ∃ z ∈ U, z ∈ U' := by
  filter_upwards [h.inter m m'.compl, h.compl m'] with v i c a b
  by_contra! n
  rw [(inter_eq_left (t := U'ᶜ)).2 n] at i
  tauto

variable [MetricSpace Z] [BorelSpace Z]

structure Locates (μ : Measure X) (A : Set Z → Set X) (ζ : X → Z) : Prop where
  measurable : Measurable ζ
  mem {U : Set Z} : MeasurableSet U → ∀ᵐ v ∂μ, v ∈ A U → ζ v ∈ closure U

theorem Events.exists_locates [ProperSpace Z] [Nonempty Z] (h : Events μ A) {K : Set Z} (k : IsCompact K) (full : ∀ᵐ v ∂μ, v ∈ A K) :
    ∃ ζ, Locates μ A ζ := by
  classical
  have pick {r : ℝ} (p : 0 < r) : ∃ f : X → ℕ, Measurable f ∧ ∀ᵐ v ∂μ, v ∈ A (ball (denseSeq Z (f v)) r) := by
    obtain ⟨T, l, m, c⟩ : ∃ T, K ⊆ T ∧ MeasurableSet T ∧ ∀ᵐ v ∂μ, v ∈ A T → ∃ i, v ∈ A (ball (denseSeq Z i) r) := by
      refine k.induction_on ⟨_, empty_subset _, measurableSet_ball, .of_forall fun _ a => ⟨0, a⟩⟩ (fun _ _ l ⟨T, s, e⟩ => ⟨T, l.trans s, e⟩)
        (fun _ _ ⟨T, l, m, c⟩ ⟨T', l', m', c'⟩ => ⟨T ∪ T', union_subset_union l l', m.union m', ?_⟩) fun z _ => ?_
      · filter_upwards [c, c', h.compl m, h.compl m', h.compl (m.union m'), h.inter m.compl m'.compl] with v
        rw [compl_union]; grind
      · obtain ⟨i, d⟩ := (denseRange_denseSeq Z).exists_dist_lt z p
        exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds d), _, subset_rfl, measurableSet_ball, .of_forall fun _ a => ⟨i, a⟩⟩
    have e v : ∃ i, (∃ j, v ∈ A (ball (denseSeq Z j) r)) → v ∈ A (ball (denseSeq Z i) r) := by
      by_cases k : ∃ j, v ∈ A (ball (denseSeq Z j) r); exacts [k.imp fun _ a _ => a, ⟨0, fun a => (k a).elim⟩]
    refine ⟨fun v => Nat.find (e v), measurable_find e fun i =>
      measurableSet_setOfPred.2 ((Measurable.exists fun _ => (h.measurable _).mem).imp (h.measurable _).mem), ?_⟩
    filter_upwards [full, c, h.inter k.measurableSet m] with v a c i
    rw [inter_eq_left.2 l] at i
    exact Nat.find_spec (e v) (c (i.1 a).2)
  choose f m e using fun n : ℕ => pick (r := 2⁻¹ ^ n) (by positivity)
  have near {U} (u : MeasurableSet U) : ∀ᵐ v ∂μ, ∀ n, v ∈ A U → ∃ z ∈ U, dist z (denseSeq Z (f n v)) < 2⁻¹ ^ n := ae_all_iff.2 fun n => by
    filter_upwards [e n, ae_all_iff.2 fun i => h.meets u (measurableSet_ball (x := denseSeq Z i) (ε := 2⁻¹ ^ n))] with v e k a using k _ a e
  obtain ⟨ζ, z, t⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := μ) (L := atTop) (f := fun n v => denseSeq Z (f n v))
    (fun n => (measurable_from_nat.comp (m n)).aemeasurable) <| by
    filter_upwards [ae_all_iff.2 e, ae_all_iff.2 fun p : ℕ × ℕ => near (measurableSet_ball (x := denseSeq Z p.1) (ε := 2⁻¹ ^ p.2))] with v e k
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric 2⁻¹ (3 / 2) (by norm_num) fun n => ?_)
    obtain ⟨z, a, b⟩ := k (f n v, n) (n + 1) (e n)
    grw [dist_triangle_left _ _ z, mem_ball.1 a, b, pow_succ]; linarith
  refine ⟨ζ, z, fun u => ?_⟩
  filter_upwards [t, near u] with v t k a
  choose z m d using (k · a)
  refine mem_closure_of_tendsto (t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)))) (.of_forall m)
  rw [dist_comm]; exact (d n).le

variable [IsFiniteMeasure ν]

theorem exists_regular (ν : Measure Z) [IsFiniteMeasure ν] (m : MeasurableSet U) {ε : ℝ} (p : 0 < ε) :
    ∃ U', MeasurableSet U' ∧ ν (frontier U') = 0 ∧ ν.real (U ∆ U') ≤ ε := by
  obtain ⟨F, l, c, small⟩ := m.exists_isClosed_sdiff_lt (μ := ν) (measure_ne_top _ _) (ε := .ofReal (ε / 2)) (by simpa)
  obtain ⟨r, t, k⟩ := exists_null_frontiers_thickening ν F
  have T := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <| (tendsto_measure_thickening_of_isClosed (μ := ν) ⟨1, one_pos, measure_ne_top _ _⟩ c).comp
    (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun n => (k n).1⟩)
  obtain ⟨n, e : ν.real (thickening (r n) F) ≤ ν.real F + ε / 2⟩ := (T.eventually_le_const (lt_add_of_pos_right _ (half_pos p))).exists
  refine ⟨_, isOpen_thickening.measurableSet, (k n).2, (measureReal_symmDiff_le (t := F) _).trans ?_⟩
  have s := self_subset_thickening (k n).1 F
  have : ν.real (U \ F) ≤ ε / 2 := (ENNReal.toReal_lt_of_lt_ofReal small).le
  rw [symmDiff_of_ge l, symmDiff_of_le s, measureReal_sdiff s c.measurableSet]; linarith

namespace Locates
variable (h : Locates μ A ζ) (k : Events μ A) (e : ∀ {U}, MeasurableSet U → ν (frontier U) = 0 → μ (A U) = ν U)
include h k e

theorem law : μ.map ζ = ν := by
  have all : μ.map ζ univ = ν univ := by
    rw [Measure.map_apply h.measurable .univ, ← e .univ (by simp)]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [k.meets .empty .empty, k.compl .empty] with v
    simp +contextual
  have : IsFiniteMeasure (μ.map ζ) := ⟨all ▸ measure_lt_top _ _⟩
  refine (Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun U m => ?_) all.symm).symm
  rw [m.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν _)]
  refine iSup₂_le fun F l => iSup_le fun c => le_trans ?_ (measure_mono l)
  obtain ⟨r, t, n⟩ := exists_null_frontiers_thickening ν F
  refine ge_of_tendsto' ((tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ c).comp t) fun i => ?_
  have o := (isOpen_thickening (δ := r i) (E := F)).measurableSet
  refine (measure_mono (self_subset_thickening (n i).1 F)).trans ?_
  rw [← e o (n i).2]
  refine (Measure.le_map_apply h.measurable.aemeasurable _).trans' (measure_mono_ae ((h.mem o).mono fun _ m a => ?_))
  exact closure_thickening_subset_cthickening (r i) F (m a)

theorem mem_iff (m : MeasurableSet U) (n : ν (frontier U) = 0) : ∀ᵐ v ∂μ, v ∈ A U ↔ ζ v ∈ U := by
  rw [← h.law k e] at n
  filter_upwards [ae_of_ae_map h.measurable.aemeasurable (measure_eq_zero_iff_ae_notMem.1 n), h.mem m, h.mem m.compl, k.compl m] with v f a b c
  rw [frontier_eq_closure_inter_closure] at f
  exact ⟨fun x => not_not.1 fun n => f ⟨a x, subset_closure n⟩, fun x => not_not.1 fun n => f ⟨subset_closure x, b (c.2 n)⟩⟩

end Locates
end FiniteCoverTheory.Shadows.Low
