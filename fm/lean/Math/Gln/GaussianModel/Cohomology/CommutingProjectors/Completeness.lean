import Gln.GaussianModel.Cohomology.CommutingProjectors.MomentDistance
import Mathlib.Topology.Order.IsLUB
noncomputable section
namespace GaussianCohomology.Spin
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent
variable {R : Type} [OpField R] {u u' : Label R ℝ} {x : R}

theorem Ioi_of_gap (s : Small u) (s' : Small u') (h : gap x u u' ≤ 0) (τ) : u (Ioi τ) * x = x * u' (Ioi τ) := by
  have z := ae_unif.1 ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) integrable_rank).1 (h.antisymm gap_nonneg))
  have lo {u : Label R ℝ} (s : Small u) {τ : ℝ} (l : τ < -1) : u (Ioi τ) = 1 := u.univ ▸ (u.eq_iff_ae measurableSet_Ioi .univ).2 (s.mono (by grind))
  have hi {u : Label R ℝ} (s : Small u) {τ : ℝ} (l : 1 ≤ τ) : u (Ioi τ) = 0 := u.empty ▸ (u.eq_iff_ae measurableSet_Ioi .empty).2 (s.mono (by grind))
  have d : Dense {τ | u (Ioi τ) * x = x * u' (Ioi τ)} := Measure.dense_of_ae (μ := volume) <| by
    filter_upwards [z, Measure.ae_ne volume (-1)] with τ e n
    rcases n.lt_or_gt with l | l; · simp [lo s l, lo s' l]
    rcases le_or_gt 1 τ with k | k; · simp [hi s k, hi s' k]
    simpa [sub_eq_zero] using e ⟨l, k⟩
  obtain ⟨σ, -, m, t⟩ := d.exists_seq_strictAnti_tendsto τ
  exact tendsto_nhds_unique (((tendsto_Ioi u (fun n => (m n).1.le) t).mul_const x).congr fun n => (m n).2) ((tendsto_Ioi u' (fun n => (m n).1.le) t).const_mul x)

theorem eq_of_gap (s : Small u) (s' : Small u') (h : gap 1 u u' ≤ 0) : u = u' :=
  Label.ext_of_generators (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi (by simpa using Ioi_of_gap s s' h)

theorem commute_of_gap (s : Small u) (h : gap x u u ≤ 0) (B) : Commute x (u B) :=
  u.in_of_generators (S := (Subring.centralizer {x}).toAddSubgroup) (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi (isClosed_centralizer _)
    (Subring.one_mem _) (by rintro _ ⟨τ, rfl⟩ _ rfl; exact (Ioi_of_gap s s h τ).symm) B x rfl

theorem exists_falling (e : ℝ → R) (D : Set ℝ) (d : ∀ᵐ τ ∂unif, τ ∈ D) (h : ∀ σ ∈ D, ∀ τ ∈ D, e σ * e τ = e (max σ τ)) :
    ∃ g : Label R ℝ, Small g ∧ ∀ᵐ τ ∂unif, g (Ioi τ) = e τ := by
  classical
  obtain ⟨P, p⟩ := exists_events (fun τ => if τ ∈ D then e τ else 0) (fun τ => by split_ifs <;> simp [*])
    fun σ τ => by split_ifs <;> simp [commute_iff_eq, *, max_comm]
  obtain ⟨G, sub, c, dense⟩ := (Measure.dense_of_ae (ae_unif.1 d)).exists_countable_dense_subset
  have := c.to_subtype; have := dense.nonempty.to_subtype
  have ms (τ : ℝ) : MeasurableSet {ω : ℝ → Bool | ω τ} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let F (ω : ℝ → Bool) (σ : G) : ℝ := if σ.1 ∈ Ioo (-1) 1 ∧ ω σ then σ else -1
  have le ω σ : -1 ≤ F ω σ ∧ F ω σ ≤ 1 := by grind
  have bdd ω : BddAbove (range (F ω)) := ⟨1, forall_mem_range.2 fun σ => (le ω σ).2⟩
  have m : Measurable fun ω => ⨆ σ, F ω σ := .iSup fun σ => .ite ((MeasurableSet.const _).inter (ms σ)) measurable_const measurable_const
  have fall σ τ : ∀ᵐ ω ∂P.law, σ ∈ D → τ ∈ D → σ ≤ τ → ω τ → ω σ := by
    refine eventually_imp_distrib_left.2 fun s => eventually_imp_distrib_left.2 fun t => eventually_imp_distrib_left.2 fun l => ?_
    exact ((P.eq_iff_ae ((ms σ).inter (ms τ)) (ms τ)).1 (by simp [← P.mul (ms σ) (ms τ), p, s, t, h, l])).mono fun _ e t => (e.2 t).1
  refine ⟨P.map _ m, small_map.2 (.of_forall fun ω => abs_le.2 ⟨le_ciSup_of_le (bdd ω) (Classical.arbitrary _) (le ..).1, ciSup_le fun _ => (le ..).2⟩), ?_⟩
  filter_upwards [d, ae_unif.2 (.of_forall fun _ h => h), ae_unif.2 (((Measure.countable_meas_level_set_pos (μ := P.law) m).ae_notMem volume).mono fun _ h _ => h)] with τ t i z
  rw [Label.map_apply _ measurableSet_Ioi, ← (p τ).trans (ite_eq_left t), P.eq_iff_ae (m measurableSet_Ioi) (ms τ)]
  filter_upwards [ae_all_iff.2 fun σ : G => (fall σ τ).and (fall τ σ), measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 z))] with ω f n
  constructor
  · intro l
    obtain ⟨σ, l⟩ := exists_lt_of_lt_ciSup (show τ < ⨆ σ, F ω σ from l)
    have k : σ.1 ∈ Ioo (-1) 1 ∧ ω σ := by grind
    exact (f σ).2 t (sub σ.2 k.1) (l.le.trans_eq (ite_eq_left k)) k.2
  · refine fun w => lt_of_le_of_ne (not_lt.1 fun l => ?_) (Ne.symm n)
    obtain ⟨σ, s, a, b⟩ := dense.exists_between (max_lt l i.1)
    have k : σ ∈ Ioo (-1) 1 := ⟨(max_lt_iff.1 a).2, b.trans i.2⟩
    exact (max_lt_iff.1 a).1.not_ge (le_ciSup_of_le (bdd ω) ⟨σ, s⟩ (ite_eq_left ⟨k, (f ⟨σ, s⟩).1 (sub s k) t b.le w⟩).ge)

theorem exists_limit (u : ℕ → Label R ℝ) (h : Summable fun k => gap 1 (u k) (u (k + 1))) :
    ∃ g, Small g ∧ Tendsto (fun k => gap 1 (u k) g) atTop (𝓝 0) := by
  let d (k) (τ : ℝ) := ‖u k (Ioi τ) * 1 - 1 * u (k + 1) (Ioi τ)‖
  have i k : Integrable (d k) unif := integrable_rank
  have m k := (i k).aemeasurable.ennreal_ofReal
  have c : ∀ᵐ τ ∂unif, Tendsto (fun k => u k (Ioi τ)) atTop (𝓝 (limUnder atTop fun k => u k (Ioi τ))) := by
    refine (ae_lt_top' (AEMeasurable.tsum (L := .unconditional _) m) ?_).mono fun τ l =>
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (by simp [d, edist_dist, dist_eq_norm]) l.ne).tendsto_limUnder
    rw [lintegral_tsum m, ← tsum_congr fun k => ofReal_integral_eq_lintegral_ofReal (i k) (.of_forall fun _ => norm_nonneg _)]
    exact h.tsum_ofReal_ne_top
  obtain ⟨g, s, e⟩ := exists_falling (fun τ => limUnder atTop fun k => u k (Ioi τ)) {τ | _} c fun σ s τ t =>
    (((Tendsto.mul s t).congr fun k => by rw [Label.mul _ measurableSet_Ioi measurableSet_Ioi, Ioi_inter_Ioi]).limUnder_eq).symm
  refine ⟨g, s, integral_zero ℝ ℝ (μ := unif) ▸ tendsto_integral_of_dominated_convergence (fun _ => 1) (fun _ => Integrable.aestronglyMeasurable integrable_rank)
    (integrable_const _) (by simp [GaussianFoundations.Laurent.rank_le_one]) ?_⟩
  filter_upwards [c, e] with τ t e
  simpa [e] using tendsto_iff_norm_sub_tendsto_zero.1 t

end GaussianCohomology.Spin
