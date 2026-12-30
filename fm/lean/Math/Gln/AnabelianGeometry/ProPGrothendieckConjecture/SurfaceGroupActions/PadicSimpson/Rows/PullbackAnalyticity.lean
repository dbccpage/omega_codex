import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.SeriesCocycleStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def RaS (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) (O : Subgroup Q) (π : X.Au → Q) : Prop := ∀ N : OpenNormalSubgroup Q, N.toSubgroup ≤ O → ∃ J : Subgroup X.Au, J ≤ X.PointwiseFixingSubgroup {t} ∧
  (∀ s ∈ J, π s ∈ N ∧ (∀ s' ∈ J, π (s * s') = π s * π s') ∧ ∀ W ∈ X.PP t Bᶜ, s • W = W → π s = 1) ∧
  ∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup ψ c → IsUnramifiedContinuousRep X t B J fun s => !![ψ (π s), c (π s); 0, 1]
def IsBoundedSeriesCocycle (N : Subgroup Q) (l : Q → ℂ_[p]) (R M : ℝ) (c : Q → ℂ_[p]⟦X⟧) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair N 1 l ∧ (∀ k, ContinuousOn (fun γ => coeff k (c γ)) N) ∧
  ∀ γ ∈ N, ‖l γ‖ * R * p ≤ 1 ∧ Bd R M (c γ) ∧ ∀ γ' ∈ N, c (γ * γ') = c γ + ex (l γ) * c γ'
theorem twistedCocycle_one_eq_zero {N : Subgroup Q} {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair N ψ c) : c 1 = 0 := by simpa [h.2.2.1] using (h.2.2.2 1 N.one_mem 1 N.one_mem).2
theorem twistedCocycle_zero {N : Subgroup Q} {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair N ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair N ψ 0 := ⟨h.1, continuousOn_const, h.2.2.1, fun a ha b hb => ⟨(h.2.2.2 a ha b hb).1, by simp⟩⟩
theorem twistedCocycle_mul_add {N : Subgroup Q} {ψ c c' : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair N ψ c) (h' : NodalCurveWithGroup.IsCharacterCocyclePair N ψ c') (a : ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair N ψ fun γ => a * c γ + c' γ :=
  ⟨h.1, (continuousOn_const.mul h.2.1).add h'.2.1, h.2.2.1, fun x hx y hy => ⟨(h.2.2.2 x hx y hy).1, by simp only [(h.2.2.2 x hx y hy).2, (h'.2.2.2 x hx y hy).2]; ring⟩⟩
theorem twistedCocycle_mono {N O : Subgroup Q} {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (l : N ≤ O) : NodalCurveWithGroup.IsCharacterCocyclePair N ψ c := ⟨h.1.mono l, h.2.1.mono l, h.2.2.1, fun a ha b hb => h.2.2.2 a (l ha) b (l hb)⟩
omit [Group Q] in
theorem continuousOn_seriesValue_of_bounded {N : Set Q} {R M : ℝ} {c : Q → ℂ_[p]⟦X⟧} (h : ∀ k, ContinuousOn (fun γ => coeff k (c γ)) N) (b : ∀ γ ∈ N, Bd R M (c γ)) {z : ℂ_[p]} (hz : ‖z‖ < R) :
    ContinuousOn (fun γ => sv (c γ) z) N := by
  have R0 : 0 < R := (norm_nonneg _).trans_lt hz
  refine continuousOn_tsum (fun k => (h k).mul continuousOn_const) ((summable_geometric_of_lt_one (r := ‖z‖ / R) (by positivity) ((div_lt_one R0).2 hz)).mul_left M) fun k γ m => ?_
  rw [norm_mul, norm_pow]; exact mp_term (b γ m) (norm_nonneg _) hz k
theorem twistedCocycle_of_isBoundedSeriesCocycle {N : Subgroup Q} {l : Q → ℂ_[p]} {R M : ℝ} {c : Q → ℂ_[p]⟦X⟧} (h : IsBoundedSeriesCocycle N l R M c) {z : ℂ_[p]} (hz : ‖z‖ < R) :
    NodalCurveWithGroup.IsCharacterCocyclePair N (fun γ => NormedSpace.exp (z * l γ)) fun γ => sv (c γ) z := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans hz.le
  have e : ∀ γ ∈ N, Bd R 1 (ex (l γ)) := fun γ m => series_bounded_expSeries Fact.out mp_norm_p R0 (h.2.2 γ m).1
  simp only [← mp_ex]
  refine ⟨continuousOn_seriesValue_of_bounded (fun k => ?_) e hz, continuousOn_seriesValue_of_bounded h.2.1 (fun γ m => (h.2.2 γ m).2.1) hz, by simp only [twistedCocycle_one_eq_zero h.1, expSeries_zero₃, mp_one], fun a ha b hb => ⟨?_, ?_⟩⟩
  · simp only [coeff_expSeries₂]; exact (h.1.2.1.pow k).mul continuousOn_const
  · simp only [(h.1.2.2.2 a ha b hb).2, Pi.one_apply, one_mul, expSeries_add₂, mp_mul (e a ha) (e b hb) hz]
  · simp only [(h.2.2 a ha).2.2 b hb, mp_add (h.2.2 a ha).2.1 (series_bounded_mul R0 (e a ha) (h.2.2 b hb).2.1) hz, mp_mul (e a ha) (h.2.2 b hb).2.1 hz]
theorem series_bound_rescale_iff {R M : ℝ} {f : ℂ_[p]⟦X⟧} {a : ℂ_[p]} : Bd R M (rescale a f) ↔ Bd (‖a‖ * R) M f := forall_congr' fun k => by
  rw [coeff_rescale, norm_mul, norm_pow, mul_pow, mul_comm (‖a‖ ^ k), mul_assoc]
theorem seriesValue_trace_eq_sum {h : ℕ} [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1) (n : ℕ) (a : Ix h → ℕ) {F : (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧} {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹)
    (hF : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), MpB ‖z‖ (F ζ)) : MpB ‖z‖ (tr p α n a F) ∧
    sv (tr p α n a F) z = ∑ ζ ∈ (torsion_tuples_finite (h := h) (p := p) Fact.out (n + 2)).toFinset, (sv (ex (∑ i, (a i : ℂ_[p]) * α i)) z * monomialCharacter ℂ_[p] a ζ) * sv (F ζ) z := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e := boundedBeyondRadius_expSeries (norm_nonneg z) hz (u := ∑ i, (a i : ℂ_[p]) * α i) (by rw [inv_mul_cancel_right₀ p0]; exact norm_pairing_sum_le_one hα a)
  have s : ∀ ζ ∈ (torsion_tuples_finite (h := h) (p := p) Fact.out (n + 2)).toFinset, MpB ‖z‖ (monomialCharacter ℂ_[p] a ζ • F ζ) := fun ζ m => boundedBeyondRadius_smul _ (hF ζ ((Set.Finite.mem_toFinset _).1 m))
  rw [tr_eq_expSeries_mul_sum Fact.out, seriesValue_mul₂ le_rfl e (boundedBeyondRadius_sum (norm_nonneg _) _ s), seriesValue_sum le_rfl _ s]
  exact ⟨boundedBeyondRadius_mul (norm_nonneg _) e (boundedBeyondRadius_sum (norm_nonneg _) _ s), (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => by rw [mp_smul, mul_assoc])⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {O : OpenNormalSubgroup Q} {π : X.Au → Q} (sb : RaS X t B O.toSubgroup π)
include sb
theorem automorphismCondition_comp_of_eventually {P : Q → Prop} (h : ∀ᶠ γ in 𝓝 1, P γ) : AutomorphismCondition X fun s => P (π s) := by
  obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 (h.and (O.isOpen.mem_nhds O.one_mem'))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
  obtain ⟨J, -, j, r⟩ := sb N fun γ m => (u1 (hN m)).2
  obtain ⟨S, s1, s2⟩ := (r 1 0 ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩).2.2.2.2.2.1 1 one_pos
  exact ⟨S, s1, fun s hs => (u1 (hN (j s (s2 s hs).1).1)).1⟩
variable (cr' : CornerRules) (hp : p ≠ 2) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) {N : OpenNormalSubgroup Q}
include cr' hp hV
theorem corner_pullback_congr {ψ c ψ' c' : Q → ℂ_[p]} (h : ∀ γ ∈ N, ψ γ = ψ' γ ∧ c γ = c' γ) :
    cr X t (fun s => ψ (π s)) (fun s => c (π s)) V = cr X t (fun s => ψ' (π s)) (fun s => c' (π s)) V := by
  obtain ⟨S, s1, s2⟩ := automorphismCondition_comp_of_eventually sb (P := (· ∈ N)) (N.isOpen.mem_nhds N.one_mem')
  exact congrFun (congrFun (((cr' p X hp t B ⊥ V hV).1 2 _ _).1 ⟨S, s1, fun s hs => by simp only [h _ (s2 s hs)]⟩) 0) 1
variable (hN : N.toSubgroup ≤ O.toSubgroup)
include hN
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem corner_pullback_sum {ι : Type} (T : Finset ι) {ψ : Q → ℂ_[p]} {c : ι → Q → ℂ_[p]} (a : ι → ℂ_[p]) (h0 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup ψ 0) (h : ∀ k ∈ T, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup ψ (c k)) :
    NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup ψ (fun γ => ∑ k ∈ T, a k * c k γ) ∧
      cr X t (fun s => ψ (π s)) (fun s => ∑ k ∈ T, a k * c k (π s)) V = ∑ k ∈ T, a k * cr X t (fun s => ψ (π s)) (fun s => c k (π s)) V := by
  obtain ⟨J, -, -, r⟩ := sb N hN
  have key := fun c c' z z' => (((cr' p X hp t B J V hV).2 _ _ _).1 (r ψ c z) (r ψ c' z')).2
  induction T using Finset.cons_induction with
  | empty =>
    have := key 0 0 h0 h0 1
    rw [show ((1 : ℂ_[p]) • (fun s => (0 : Q → ℂ_[p]) (π s)) + fun s => (0 : Q → ℂ_[p]) (π s)) = fun s => (0 : Q → ℂ_[p]) (π s) by ext; simp, one_mul, left_eq_add] at this
    exact ⟨h0, this⟩
  | cons k T _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sum_cons]
    exact ⟨twistedCocycle_mul_add h.1 (ih h.2).1 _, (key _ _ h.1 (ih h.2).1 (a k)).trans (by rw [(ih h.2).2])⟩
theorem exists_series_eq_corner_pullback (an : CornerAnalyticAlongLine) {l : Q → ℂ_[p]} {R M : ℝ} {c : Q → ℂ_[p]⟦X⟧} (h : IsBoundedSeriesCocycle N.toSubgroup l R M c) {a : ℂ_[p]} (a0 : a ≠ 0) (ha : ‖a‖ < R) :
    ∃ E, (∃ M', Bd ‖a‖ M' E) ∧ ∀ z, ‖z‖ < ‖a‖ → sv E z = cr X t (fun s => NormedSpace.exp (z * l (π s))) (fun s => sv (c (π s)) z) V := by
  obtain ⟨J, j1, j2, r⟩ := sb N hN
  have M0 := nonneg_of_series_bounded (h.2.2 1 (one_mem _)).2.1
  have R0 : 0 < R := (norm_nonneg _).trans_lt ha
  have n0 := norm_pos_iff.2 a0
  obtain ⟨b, b0, hb⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (M + 1)⁻¹) (by positivity)
  have bM : ‖b‖ * M ≤ 1 := by
    rw [← one_div, lt_div_iff₀ (by positivity)] at hb; nlinarith
  have bd : ∀ γ ∈ N, Bd R 1 (b • c γ) := fun γ m => series_bounded_mono (series_bounded_smul b (h.2.2 γ m).2.1) R0.le le_rfl bM
  have c1 : c 1 = 0 := by simpa [twistedCocycle_one_eq_zero h.1, expSeries_zero₃] using (h.2.2 1 (one_mem _)).2.2 1 (one_mem _)
  obtain ⟨E, M', e1, e2, -⟩ := an p X hp t B J (fun s => a * l (π s) + 0) (r 1 _ (twistedCocycle_mul_add h.1 (twistedCocycle_zero h.1) a)) j1 (fun s hs => by
      rw [add_zero, norm_mul, mul_comm ‖a‖]
      exact le_trans (by gcongr) (h.2.2 _ (j2 s hs).1).1) V hV (fun s => rescale a (b • c (π s)))
    (fun s hs => ⟨series_bound_rescale_iff.2 (series_bounded_mono (bd _ (j2 s hs).1) (by positivity) (by linarith) le_rfl), fun s' hs' => by
      rw [(j2 s hs).2.1 s' hs', (h.2.2 _ (j2 s hs).1).2.2 _ (j2 s' hs').1, smul_add, ← mul_smul_comm, map_add, map_mul, growth_rescale_ex, add_zero, mul_comm a]⟩)
    (fun δ d0 => automorphismCondition_comp_of_eventually sb (P := fun γ => Bd 1 δ (rescale a (b • c γ))) (by
      obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖a‖ / R) (by positivity) ((div_lt_one R0).2 ha)).eventually (ge_mem_nhds d0))
      have m := N.isOpen.mem_nhds N.one_mem'
      have : ∀ k ∈ Finset.range K, ∀ᶠ γ in 𝓝 1, ‖b * coeff k (c γ)‖ * ‖a‖ ^ k ≤ δ := fun k _ =>
        (((continuousAt_const.mul ((h.2.1 k).continuousAt m)).norm.mul continuousAt_const).eventually_lt continuousAt_const (by simpa [c1] using d0)).mono fun _ => le_of_lt
      filter_upwards [(eventually_all_finset _).2 this, m] with γ k1 k2
      rw [series_bound_rescale_iff, mul_one]
      intro k
      rcases lt_or_ge k K with k3 | k3
      · exact k1 k (Finset.mem_range.2 k3)
      · exact (mp_term (bd γ k2) n0.le ha k).trans ((one_mul _).trans_le (hK k k3))))
    fun W hW s hs e => by rw [(j2 s hs).2.2 W hW e, c1, smul_zero, map_zero]
  refine ⟨b⁻¹ • rescale a⁻¹ E, ⟨_, series_bounded_smul _ (series_bound_rescale_iff.2 (by rwa [norm_inv, inv_mul_cancel₀ n0.ne']))⟩, fun z hz => ?_⟩
  have e3 : cr X t _ (fun s => sv (rescale a (b • c (π s))) (a⁻¹ * z)) V = sv E (a⁻¹ * z) := e2 (a⁻¹ * z) (by rwa [norm_mul, norm_inv, inv_mul_lt_one₀ n0])
  have zc := twistedCocycle_of_isBoundedSeriesCocycle h (hz.trans ha)
  have e4 := (corner_pullback_sum sb cr' hp hV hN {()} (c := fun _ γ => sv (c γ) z) (fun _ => b) (twistedCocycle_zero zc) fun _ _ => zc).2
  have e5 : ∀ y, a⁻¹ * z * (a * y + 0) = z * y := fun y => by field_simp; ring
  simp only [Finset.sum_singleton] at e4
  simp only [mp_rescale, mp_smul, mul_inv_cancel_left₀ a0, e5, e4] at e3
  rw [mp_smul, mp_rescale, ← e3, inv_mul_cancel_left₀ (norm_pos_iff.1 b0)]
end ProPGrothendieck.PadicSimpsonCocycles
