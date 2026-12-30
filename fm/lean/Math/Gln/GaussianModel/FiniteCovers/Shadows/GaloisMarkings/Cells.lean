import Gln.GaussianModel.FiniteCovers.Averages.Calculus
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set Metric
variable {Z : Flow} {U U' : Set Z} {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E'] {f : Z → E}

structure Jordan (U : Set Z) : Prop where
  measurable : MeasurableSet U
  out : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, ζ' ∈ U ↔ ζ ∈ U

theorem null_frontier_iff : volume (frontier U) = 0 ↔ ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, ζ' ∈ U ↔ ζ ∈ U :=
  measure_eq_zero_iff_ae_notMem.trans <| eventually_congr <| .of_forall fun ζ => by
    rw [← mem_compl_iff, compl_frontier_eq_union_interior, mem_union, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
    by_cases h : ζ ∈ U <;> simp only [h, iff_true, iff_false]
    exacts [or_iff_left fun k => mem_of_mem_nhds k h, or_iff_right fun k => h (mem_of_mem_nhds k)]

theorem Jordan.inter (h : Jordan U) (k : Jordan U') : Jordan (U ∩ U') :=
  ⟨h.1.inter k.1, (h.2.and k.2).mono fun _ e => (e.1.and e.2).mono fun _ e => e.1.and e.2⟩

variable (Z) in
abbrev zone (B : ℝ) : Set Z := Z.pos ⁻¹' Ioo (-B) B

theorem jordan_zone (B) : Jordan (zone Z B) := ⟨measurableSet_Ioo.preimage (by fun_prop), null_frontier_iff.1 <|
  measure_mono_null (Z.continuous_pos.frontier_preimage_subset _) <| by
    rw [Z.volume_preimage_pos isClosed_frontier.measurableSet]; exact (convex_Ioo _ _).addHaar_frontier _⟩

theorem volume_zone (B) : volume (zone Z B) = .ofReal (B + B) := by simp [zone, Z.volume_preimage_pos measurableSet_Ioo]

instance {B} : IsFiniteMeasure (volume.restrict (zone Z B)) := isFiniteMeasure_restrict.2 (by simp [volume_zone])

structure Riemann (f : Z → E) : Prop where
  measurable : StronglyMeasurable f
  bounded : Bornology.IsBounded (range f)
  continuous : ∀ᵐ ζ, ContinuousAt f ζ

namespace Riemann

theorem of_real {f : Z → ℝ} (h : BddReal f) (c : ∀ᵐ ζ, ContinuousAt f ζ) : Riemann f :=
  ⟨h.measurable.stronglyMeasurable, by simpa [isBounded_iff_forall_norm_le] using h.bounded, c⟩

theorem of_flags {L : Lin} [World L] {m : Z → L.SubspaceFlag} (h : BddFlags m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) : Riemann fun ζ => Sq.mk (m ζ) :=
  ⟨h.measurable, (isBounded_iff_subset_closedBall (Sq.mk 0)).2 (h.bounded.imp fun _ k => range_subset_iff.2 fun ζ =>
    show d2 _ _ ≤ _ by simpa using k ζ), c⟩

theorem prod {g : Z → E'} (h : Riemann f) (k : Riemann g) : Riemann fun ζ => (f ζ, g ζ) :=
  ⟨h.1.prodMk k.1, (h.2.prod k.2).subset (range_pair_subset ..), (h.3.and k.3).mono fun _ c => c.1.prodMk c.2⟩

theorem pi {ι : Type} [Fintype ι] {f : ι → Z → E} (h : ∀ i, Riemann (f i)) : Riemann fun ζ i => f i ζ :=
  ⟨FiniteCoverTheory.Averages.stronglyMeasurable_pi fun i => (h i).1, (Bornology.IsBounded.pi fun i => (h i).2).subset (range_subset_iff.2 fun ζ _ _ => ⟨ζ, rfl⟩),
    (ae_all_iff.2 fun i => (h i).3).mono fun _ => continuousAt_pi.2⟩

theorem bddReal (h : Riemann f) {g : Z → Z} (m : Measurable g) : BddReal fun ζ => dist (f ζ) (f (g ζ)) :=
  ⟨(h.1.dist (h.1.comp_measurable m)).measurable, (isBounded_range_iff.1 h.2).imp fun _ k _ => by simpa using k ..⟩

end Riemann

theorem exists_small (Z : Flow) (B) {r : ℝ} (p : 0 < r) : ∃ (t : ℕ) (x : Fin t → Z) (k : Z → Fin t), Measurable k ∧
    (∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, k ζ' = k ζ) ∧ ∀ ζ ∈ zone Z B, dist (x (k ζ)) ζ ≤ r := by
  classical
  choose ρ m n using fun ζ : Z => exists_null_frontier_thickening volume {ζ} (half_pos p)
  simp only [thickening_singleton, null_frontier_iff] at n
  obtain ⟨s, c⟩ := (Z.isCompact_preimage_pos (isCompact_Icc (a := -B) (b := B))).elim_finite_subcover (fun ζ => ball ζ (ρ ζ)) (fun _ => isOpen_ball)
    fun ζ _ => mem_iUnion.2 ⟨ζ, mem_ball_self (m ζ).1⟩
  let k (ζ : Z) := Fintype.equivFin (s → Prop) fun i => ζ ∈ ball i.1 (ρ i)
  refine ⟨_, k.invFun, k, Measurable.of_discrete.comp (.of_eval fun _ => measurable_mem.2 measurableSet_ball),
    (ae_all_iff.2 fun i : s => n i).mono fun ζ h => (eventually_all.2 h).mono fun _ e => by simp only [k, e], fun ζ h => ?_⟩
  obtain ⟨i, j, l⟩ := mem_iUnion₂.1 (c (Ioo_subset_Icc_self h))
  have l' := (congrFun ((Fintype.equivFin _).injective (k.apply_invFun_apply (a := ζ))) ⟨i, j⟩).mpr l
  linarith [dist_triangle_right (k.invFun (k ζ)) ζ i, mem_ball.1 l, mem_ball.1 l', (m i).2]

theorem Riemann.exists_cells (h : Riemann f) (B) {ε : ℝ} (p : 0 < ε) : ∃ (t : ℕ) (x : Fin t → Z) (k : Z → Fin t), Measurable k ∧
    (∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, k ζ' = k ζ) ∧ (∀ l, volume.real (k ⁻¹' {l} ∩ zone Z B) ≤ ε) ∧ ∫ ζ in zone Z B, dist (f ζ) (f (x (k ζ))) < ε := by
  obtain ⟨r, -, q, z⟩ := exists_seq_strictAnti_tendsto' (half_pos p)
  choose t x k m c d using fun n => exists_small Z B (q n).1
  obtain ⟨C, b⟩ := isBounded_range_iff.1 h.2
  have l := tendsto_integral_of_dominated_convergence (μ := volume.restrict (zone Z B)) (f := 0) (fun _ => C)
    (fun n => (h.bddReal (Measurable.of_discrete (f := x n) |>.comp (m n))).measurable.aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => by simpa using b ..) <| (ae_restrict_iff' (jordan_zone B).1).2 <| h.3.mono fun ζ c i => by
      simpa using (tendsto_const_nhds (x := f ζ)).dist (c.tendsto.comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (d · ζ i) z)))
  obtain ⟨n, l⟩ := (l.eventually_lt_const (u := ε) (by simpa)).exists
  refine ⟨_, x n, k n, m n, c n, fun i => ENNReal.toReal_le_of_le_ofReal p.le ?_, l⟩
  refine (measure_mono (t := Z.pos ⁻¹' closedBall (Z.pos (x n i)) (ε / 2)) ?_).trans ?_
  · rintro ζ ⟨rfl, h⟩; exact mem_closedBall'.2 ((Z.abs_pos_sub_le ..).trans ((d n ζ h).trans (q n).2.le))
  · rw [Z.volume_preimage_pos measurableSet_closedBall, Real.volume_closedBall, mul_div_cancel₀ _ two_ne_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {t : ℕ} {k : Ω → Fin t} {F : Fin t → Ω → ℝ}

theorem sum_cells {F : Ω → ℝ} (m : Measurable k) (b : BddReal F) : ∑ l, ∫ ω in k ⁻¹' {l}, F ω ∂ν = ∫ ω, F ω ∂ν := by
  rw [← integral_iUnion_fintype (fun _ => m (.singleton _)) (pairwise_disjoint_fiber k) fun _ => b.integrable]
  simp [← preimage_iUnion, iUnion_of_singleton]

theorem abs_cells_le {G D : Ω → ℝ} {K : ℝ} (m : Measurable k) (b : ∀ l, BddReal (F l)) (g : BddReal G) (d : BddReal D)
    (h : ∀ ω, |G ω - F (k ω) ω| ≤ K * D ω) : |∫ ω, G ω ∂ν - ∑ l, ∫ ω in k ⁻¹' {l}, F l ω ∂ν| ≤ K * ∫ ω, D ω ∂ν := by
  rw [← sum_cells m g, ← sum_cells m d, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_sub g.integrable (b l).integrable, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (G := ℝ) (d.integrable.const_mul K) (ae_restrict_of_forall_mem (m (.singleton _)) (by rintro ω rfl; exact h ω))

theorem integral_mul_le {u F : Ω → ℝ} {M : ℝ} (m : Measurable u) (i : ∀ ω, u ω ∈ Icc 0 1) (b : BddReal F)
    (h : ∀ τ, ∫ ω in {ω | τ ≤ u ω}, F ω ∂ν ≤ M) : ∫ ω, u ω * F ω ∂ν ≤ M := by
  let G (p : Ω × unitInterval) := {p : Ω × unitInterval | p.2.1 ≤ u p.1}.indicator (F ·.1) p
  have g : Integrable G (ν.prod volume) := ((b.comp measurable_fst).indicator (measurableSet_le (by fun_prop) (by fun_prop))).integrable
  have e (ω) : ∫ τ, G (ω, τ) = u ω * F ω :=
    (integral_indicator_const (F ω) (measurableSet_Iic (a := (⟨_, i ω⟩ : unitInterval)))).trans (by simp [Measure.real, (i ω).1])
  simp only [← e]; rw [← integral_prod _ g, integral_prod_symm _ g]
  exact (integral_mono g.integral_prod_right (integrable_const M) fun τ =>
    (integral_indicator (measurableSet_le measurable_const m)).trans_le (h τ)).trans (by simp)

end FiniteCoverTheory.Shadows.Principle
