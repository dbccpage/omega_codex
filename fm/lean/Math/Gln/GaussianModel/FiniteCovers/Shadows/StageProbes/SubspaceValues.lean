import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.WindowLimit
import Gln.GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Metric
open GaussianFoundations.Integers (locDist thickDist)
variable {L L₁ L' : Lin} [World L] [Sheaves L] [Places L] [World L₁] [World L'] [Sheaves L'] [Places L'] {Z : Flow} {B : ℝ}

theorem Parts.ae_val_eq (Q : Parts L Z B) {X : L.Sub Unit} {Y : Z → L.Sub Unit} (c : Continuous Y)
    (h : ∀ u, ∀ ε > 0, ∃ t > (0 : ℝ), ∃ r > 0, ∀ U ⊆ ball u r, MeasurableSet U → ddeg (Q.part U) * distAt (t • Q.part U) X (Y u) ≤ ε * ddeg (Q.part U)) :
    ∀ᵐ v ∂weight Q.J, val v X = val v (Y (Q.ζ v)) := by
  let f v := dist (val v X) (val v (Y (Q.ζ v)))
  have i {g : L.Place → Z} (m : Measurable g) V : Integrable (fun v => dist (val v X) (val v (Y (g v)))) (weight V) :=
    .of_bound ((continuous_dist_val₂ (T := L.Place × Z) continuous_fst continuous_const (c.comp continuous_snd)).measurable.comp
      (measurable_id.prodMk m)).aestronglyMeasurable 1 (.of_forall fun v => by
        rw [Real.norm_of_nonneg dist_nonneg, dist_eq_rk]; exact (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))
  have all U : (weight (Q.part U)).real univ = ddeg (Q.part U) := by simp [← integral_indicator_order, integral_order (Q.nonneg U)]
  suffices ∫ v, f v ∂weight Q.J ≤ 0 from
    ((integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg) (i Q.measurable_ζ _)).1 (this.antisymm (by positivity))).mono fun _ => dist_eq_zero.1
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => 2 * ε * ddeg Q.J) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => ?_)
  have j V := (i Q.measurable_ζ V).sub' (integrable_const (2 * ε))
  have sub U : ∫ v, (f v - 2 * ε) ∂weight (Q.part U) ≤ 0 ↔ ∫ v, f v ∂weight (Q.part U) ≤ 2 * ε * ddeg (Q.part U) := by
    rw [integral_sub (i Q.measurable_ζ _) (integrable_const _), integral_const, all, sub_nonpos, smul_eq_mul, mul_comm]
  have e {U} (m : MeasurableSet U) : weight (Q.part U) = (weight Q.J).restrict (Q.event U) := by
    rw [weight, weight, restrict_withDensity (Q.events.measurable U), ← withDensity_indicator (Q.events.measurable U)]
    exact withDensity_congr_ae ((Q.order_event m).mono fun v e => by by_cases x : v ∈ Q.event U <;> simp [e, x])
  obtain ⟨T, l, m, k⟩ : ∃ T, Z.pos ⁻¹' Icc (-B) B ⊆ T ∧ MeasurableSet T ∧ ∀ U ⊆ T, MeasurableSet U → ∫ v, (f v - 2 * ε) ∂weight (Q.part U) ≤ 0 := by
    have near u : ∃ r > 0, ∀ U ⊆ ball u r, MeasurableSet U → ∫ v, (f v - 2 * ε) ∂weight (Q.part U) ≤ 0 := by
      obtain ⟨t, t0, r, r0, h⟩ := h u ε p
      obtain ⟨s, s0, d⟩ := nhds_basis_closedBall.eventually_iff.1 ((c.tendsto u).eventually (closedBall_mem_nhds _ p))
      refine ⟨min r s, by positivity, fun U l m => (sub U).2 ?_⟩
      have a : ∫ v, dist (val v X) (val v (Y u)) ∂weight (Q.part U) ≤ ddeg (Q.part U) * distAt (t • Q.part U) X (Y u) := by
        have := integral_dist_le (smul_div_nonneg t0.le (Q.nonneg U)) X (Y u)
        rw [integral_congr_ae ((order_smul (Q.nonneg U) t0.le).mono fun v e => congrArg (· * dist (val v X) (val v (Y u))) e)] at this
        simpa [mul_assoc, integral_const_mul, t0, integral_weight] using this
      refine (integral_mono_ae (i Q.measurable_ζ _) ((i (measurable_const (a := u)) _).add (integrable_const ε)) ?_).trans ?_
      · rw [e m]
        refine (ae_restrict_iff' (Q.events.measurable U)).2 ((Q.locates.mem m).mono fun v k x => (dist_triangle_right _ _ (val v (Y u))).trans ?_)
        exact add_le_add le_rfl (((val v).dist_le ..).trans (d (closure_ball_subset_closedBall (closure_mono (l.trans (ball_subset_ball (min_le_right ..))) (k x)))))
      · rw [integral_add' (i measurable_const _) (integrable_const _), integral_const, all, smul_eq_mul]
        linarith [h U (l.trans (ball_subset_ball (min_le_left ..))) m]
    refine (Z.isCompact_preimage_pos isCompact_Icc).induction_on ⟨_, empty_subset _, measurableSet_ball, (near 1).choose_spec.2⟩
      (fun _ _ l ⟨T, s, e⟩ => ⟨T, l.trans s, e⟩) (fun _ _ ⟨T, l, m, c⟩ ⟨T', l', m', c'⟩ => ⟨T ∪ T', union_subset_union l l', m.union m', fun U s u => ?_⟩)
      fun z _ => let ⟨r, p, k⟩ := near z; ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z p), _, subset_rfl, measurableSet_ball, k⟩
    refine (add_nonpos (c _ inter_subset_right (u.inter m)) (c' _ (by grind) (u.inter m.compl))).trans_eq' ?_
    rw [e u, e (u.inter m), e (u.inter m.compl), ← integral_inter_add_sdiff (s := Q.event U) (Q.events.measurable T) (j _).integrableOn]
    congr 1 <;> refine setIntegral_congr_set (eventuallyEqSet_iff.2 ?_)
    · exact Q.events.inter u m
    · filter_upwards [Q.events.inter u m.compl, Q.events.compl m] with v; grind
  have r := measurableSet_region Z B
  have := k _ ((preimage_mono Ioo_subset_Icc_self).trans l) r
  rwa [e r, Measure.restrict_eq_self_of_ae_mem, sub] at this
  filter_upwards [Q.locates.mem_iff Q.events Q.weight_event r (Measure.absolutelyContinuous_restrict (null_frontier Z (convex_Ioo ..))),
    Q.preserving.quasiMeasurePreserving.ae (ae_restrict_mem r)] with v a using a.2

variable (S : Stage L Z)

abbrev curves := S.ground.old S.E

variable {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (ξ : ℕ → ℝ) {X Y : L.Sub Unit}

def low (X : L.Sub Unit) : L₁.Sub Unit := Λ.lim fun n => S.E.act (Z.real (ξ n))⁻¹ X

structure Diagonal (δ : Ext L L₁) : Prop where
  keeps : δ.Keeps
  lim (X : L.Sub Unit) : Λ.To (fun _ => X) (δ X)

variable {S Λ ξ} {Q : Parts L₁ Z B} {δ : Ext L L₁}

namespace Follows
variable (h : Follows S Λ ξ Q)
include h

theorem to_low (m : S.E.field X) : Λ.To (fun n => S.E.act (Z.real (ξ n))⁻¹ X) (low S Λ ξ X) ∧ Neutral (low S Λ ξ X) := by
  have near ε (p : 0 < ε) : ∀ᶠ n in 𝒰, ∃ Y, Bdl Y ∧ dist Y (S.E.act (Z.real (ξ n))⁻¹ X) ≤ ε ∧ ht Y / 1 ≤ 0 + ε := by
    obtain ⟨C, c⟩ := ((curves S).isCode m).cheap ε p
    filter_upwards [((Real.tendsto_exp_neg_atTop_nhds_zero.comp h.far).const_mul C).eventually_le_const (u := ε) (by simpa)] with n l
    obtain ⟨Y, b, d, k⟩ := c (Z.real (ξ n))⁻¹
    exact ⟨Y, b, d, by simpa using k.trans (by simpa [Flow.exp] using l)⟩
  have t := Λ.to_lim fun ε p => ⟨_, near ε p⟩
  have ⟨b, l⟩ := (Λ.ht_le_iff t).2 near
  exact ⟨t, b, l.antisymm (Degrees.ht_nonneg b)⟩

theorem dist_low (m : S.E.field X) (m' : S.E.field Y) : dist (low S Λ ξ X) (low S Λ ξ Y) = dist X Y :=
  tendsto_nhds_unique ((h.to_low m).1.tendsto_dist (h.to_low m').1) (tendsto_const_nhds.congr fun _ => ((S.E.act _).dist_eq m m').symm)

theorem continuous_low (m : S.E.field X) : Continuous fun z => low S Λ ξ (S.E.act z X) := by
  simpa only [Metric.continuous_iff, h.dist_low (S.E.act.mem _ m) (S.E.act.mem _ m)] using S.E.act.continuous m

theorem crosses (d : Diagonal Λ δ) (m : S.E.field X) (u : Z) {ε : ℝ} (p : 0 < ε) : ∃ t > (0 : ℝ), ∃ r > 0, ∀ U ⊆ ball u r, MeasurableSet U →
    ddeg (Q.part U) * distAt (t • Q.part U) (δ X) (low S Λ ξ (S.E.act u⁻¹ X)) ≤ ε * ddeg (Q.part U) := by
  have code := (curves S).isCode m
  obtain ⟨t, t0, c⟩ := code.crosses _ (half_pos p)
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuous_iff.1 code.uniformContinuous _ (half_pos p)
  refine ⟨t, t0, r, r0, fun U l k => ?_⟩
  by_cases z : ddeg (Q.part U) = 0
  · simp [z]
  have k' := k.inter (measurableSet_region Z B)
  refine le_of_forall_pos_le_add fun η q => le_of_tendsto_of_tendsto ((tendsto_divisorDegree Λ _).mul ((d.lim X).tendsto_distAt
    (h.to_low (S.E.act.mem u⁻¹ m)).1 (V := t • Q.part U) (by simp [z, t0.ne']))) (((tendsto_divisorDegree Λ _).const_mul ε).add_const η) ?_
  filter_upwards [((c 1 (B + B)).comp (tendsto_atTop_add_const_right _ (-B) h.far)).eventually_le_const (ENNReal.ofReal_pos.2 q)] with n small
  have w := h.window k n
  let μ := (weights S.Θ.primes).restrict (marked S (ξ n) (U ∩ Z.pos ⁻¹' Ioo (-B) B))
  obtain ⟨A, bad, a, same⟩ := exists_measurable_superset μ
    {ω | ¬thickDist S.Θ.primes ω (t * Z.exp 1) (S.E.act 1 X) (S.E.act (1 * (S.T.θ ω)⁻¹) X) ≤ ε / 2}
  replace small : μ.real A ≤ η := ENNReal.toReal_le_of_le_ofReal q.le <| same.trans_le <| small.trans' <| by
    rw [Function.comp_apply, window_eq_restrict]
    exact Measure.restrict_mono (fun ω x => by have := log_mem x; grind) le_rfl _
  have i : Integrable (A.indicator (1 : Integers.PrimePlace L → ℝ)) μ := (integrable_const _).indicator a
  rw [map_smul, ← Integers.integral_locDist_mul _ _ w.nonneg t0, ← integral_weight, ← (w.preserving k').map_eq,
    integral_map measurable_snd.aemeasurable (Integers.measurable_locDist _ _ measurable_id' ((measurable_order _).const_mul t)).aestronglyMeasurable]
  refine (integral_mono_of_nonneg (.of_forall fun _ => Integers.locDist_nonneg ..) ((integrable_const ε).add i) ?_).trans ?_
  · filter_upwards [w.order_marked k', ae_restrict_mem (measurableSet_marked S _ k')] with ω e x
    by_cases y : ω ∈ A
    · exact (Integers.locDist_le_card ..).trans (by simp [y, p.le])
    have := near (a := u⁻¹ * (Z.real (ξ n))⁻¹) (b := (S.T.θ ω)⁻¹) <| by
      rw [← mul_inv_rev, dist_inv_inv, Z.real_comm, ← dist_mul_right _ _ (Z.real (ξ n))⁻¹, mul_inv_cancel_right]; exact mem_ball'.1 (l x.1)
    have b := not_not.1 (mt (@bad ω) y)
    simp only [thickDist, Z.exp_one, mul_one, one_mul, S.E.act.one_apply m] at b
    grw [Integers.locDist_le_add _ _ _ _ X (S.E.act (S.T.θ ω)⁻¹ X), e, b, ← S.E.act.mul_apply _ _ m, this]; simp [y]
  · grw [integral_add' (integrable_const _) i, integral_indicator_one a, small, w.degree_eq₂ k']; simp [μ, mul_comm]

theorem pure (d : Diagonal Λ δ) (e : Ext L₁ L') (m : S.E.field X) :
    ∀ᵐ v ∂weight (Q.map e).J, ∀ z, val v (e (δ (S.E.act z X))) = val v (e (low S Λ ξ (S.E.act (z * ((Q.map e).ζ v)⁻¹) X))) := by
  have one z := (Q.map e).ae_val_eq (X := e (δ (S.E.act z X))) (e.continuous.comp ((h.continuous_low (S.E.act.mem z m)).comp continuous_inv))
    fun u ε p => by simpa only [Parts.map_part, Function.comp_apply, ← map_smul, e.divisorDegree_div, e.distAt_eq] using h.crosses d (S.E.act.mem z m) u p
  filter_upwards [ae_all_iff.2 fun n => one (TopologicalSpace.denseSeq Z n)] with v k
  refine isClosed_property (TopologicalSpace.denseRange_denseSeq Z) (isClosed_eq ?_ ?_) fun n => by rw [S.E.act.mul_apply _ _ m]; exact k n
  · exact (val v).continuous.comp (e.continuous.comp (δ.continuous.comp (S.E.act.continuous m)))
  · exact (val v).continuous.comp (e.continuous.comp ((h.continuous_low m).comp (continuous_mul_const _)))

end Follows
end FiniteCoverTheory.Shadows.Low
