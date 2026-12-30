import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.NonBridgeGraph

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem sum_main (hF : FlowExistence) {Y : GenusWeightedGraph} (hc : Y.IsConnectedGraph) (hq : Y.IsConnectedWithoutBridges) {v₀ : Y.V} (h₀ : Y.GraphVertexCondition v₀) :
    ∑ v with Y.GraphVertexCondition v, Y.dp v = Y.eu := by
  have hcnt := sum_count hF hc hq h₀
  have hoff : ∀ v, ¬ Y.GraphVertexCondition v → Y.dp v = -2 := by
    intro v hv
    have hg : Y.g v = 0 := by
      by_contra h; exact hv (Or.inl (Nat.pos_of_ne_zero h))
    have he : ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H) = ∅ := by
      ext η; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hv (Or.inr ⟨η, h.1, h.2⟩)
    unfold GenusWeightedGraph.dp; rw [he, hg]; simp
  have A : Y.eu = ∑ v, Y.dp v + ∑ η, if Y.Br η then (1 : ℤ) else 0 := by
    unfold GenusWeightedGraph.eu
    simp only [degree_eq_add_card_bridges, Finset.sum_add_distrib, sum_sum_bridge_indicator_eq]
  have B : ∑ v, Y.dp v = ∑ v, (if Y.GraphVertexCondition v then Y.dp v else 0) +
      (-2) * ∑ v, (if Y.GraphVertexCondition v then (0 : ℤ) else 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : Y.GraphVertexCondition v
    · simp [h]
    · simp [h, hoff v h]
  rw [Finset.sum_filter]
  linarith

theorem not_bridge_of_semistable_of_sum_eq {Y : GenusWeightedGraph} (hc : Y.IsConnectedGraph) {v₀ : Y.V} (h₀ : Y.GraphVertexCondition v₀)
    (hm : ∑ v with Y.GraphVertexCondition v, Y.dp v = Y.eu) (hs : Y.IsSemistableGraph) : ∀ η, ¬ Y.Br η := by
  have hnn : ∀ v, 0 ≤ Y.dg v - if Y.GraphVertexCondition v then Y.dp v else 0 := by
    intro v
    by_cases h : Y.GraphVertexCondition v
    · rw [if_pos h, degree_eq_add_card_bridges]
      have : 0 ≤ ∑ η, (if Y.s η = v ∧ Y.Br η then (1 : ℤ) else 0) :=
        Finset.sum_nonneg fun η _ => by split_ifs <;> norm_num
      linarith
    · rw [if_neg h]; linarith [hs v]
  have hz : ∑ v, (Y.dg v - if Y.GraphVertexCondition v then Y.dp v else 0) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hm]
    unfold GenusWeightedGraph.eu; ring
  have hno : ∀ η, Y.GraphVertexCondition (Y.s η) → ¬ Y.Br η := by
    intro η hl hb
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn v).1 hz (Y.s η) (Finset.mem_univ _)
    rw [if_pos hl, degree_eq_add_card_bridges] at h0
    have h1 : ∑ θ, (if Y.s θ = Y.s η ∧ Y.Br θ then (1 : ℤ) else 0) = 0 := by linarith
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => by split_ifs <;> norm_num).1 h1 η
      (Finset.mem_univ _)
    rw [if_pos ⟨rfl, hb⟩] at h2
    exact one_ne_zero h2
  have hall : ∀ w, Y.GraphVertexCondition w := fun w =>
    hc.2 Y.GraphVertexCondition (fun η h => Or.inr ⟨Y.ι η, rfl, fun hb => hno η h (br_of_br_iota hb)⟩) v₀ w h₀
  exact fun η => hno η (hall _)

theorem graphSumStatement_of_flowExistence : FlowExistence → GraphSumStatement := by
  intro hF Y
  refine ⟨vertex_condition_iff_nonneg_of_flowExistence hF Y, fun hc hq he => ?_⟩
  obtain ⟨v₀, h₀⟩ := sum_ne hF hc he
  have hm := sum_main hF hc hq h₀
  exact ⟨hm, fun hs => not_bridge_of_semistable_of_sum_eq hc h₀ hm hs⟩

end ProPGrothendieck.NodalCurveReduction
