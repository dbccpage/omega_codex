import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.CutEdge

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem bridge_reverse_iff {Y : GenusWeightedGraph} (η : Y.H) : Y.Br (Y.ι η) ↔ Y.Br η :=
  ⟨br_of_br_iota, fun h => br_of_br_iota (η := Y.ι η) (by rwa [(Y.inv η).1])⟩

theorem ncard_halfEdges_eq_sum_ite {Y : GenusWeightedGraph} (P : Y.H → Prop) :
    ((({η | P η} : Set Y.H).ncard : ℕ) : ℤ) = ∑ η, if P η then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  simp

theorem flow_eq_zero_of_bridge (hF : FlowExistence) {Y : GenusWeightedGraph} {a : Y.H → ℚ} (ha : Y.HalfEdgeWeightCondition a) {η : Y.H} (hb : Y.Br η) : a η = 0 :=
  ((hF Y ℚ).1 η).1 hb a ha

theorem sum_not_one (hF : FlowExistence) {Y : GenusWeightedGraph} (v : Y.V) :
    ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H).ncard ≠ 1 := by
  intro h
  obtain ⟨η₀, hη₀⟩ := Set.ncard_eq_one.1 h
  have hm : Y.s η₀ = v ∧ ¬ Y.Br η₀ := by
    have : η₀ ∈ ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H) := by rw [hη₀]; rfl
    exact this
  apply hm.2
  refine ((hF Y ℚ).1 η₀).2 (fun a ha => ?_)
  have hs := ha.2 v
  rw [Finset.sum_eq_single η₀] at hs
  · exact hs
  · intro θ hθ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    by_cases hb : Y.Br θ
    · exact flow_eq_zero_of_bridge hF ha hb
    · exfalso; apply hne
      have : θ ∈ ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H) := ⟨hθ, hb⟩
      rw [hη₀] at this; exact this
  · intro h; exfalso; apply h; simp [hm.1]

theorem vertex_condition_iff_nonneg_of_flowExistence (hF : FlowExistence) (Y : GenusWeightedGraph) (v : Y.V) : Y.GraphVertexCondition v ↔ 0 ≤ Y.dp v := by
  have h1 := sum_not_one hF (Y := Y) v
  have hfin : ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H).Finite := Set.toFinite _
  unfold GenusWeightedGraph.GraphVertexCondition GenusWeightedGraph.dp
  constructor
  · rintro (hg | ⟨η, hη, hb⟩)
    · have : 1 ≤ Y.g v := hg
      omega
    · have : 0 < ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H).ncard := (Set.ncard_pos hfin).2 ⟨η, hη, hb⟩
      omega
  · intro h
    by_cases hg : 0 < Y.g v
    · exact Or.inl hg
    · right
      have : ({η | Y.s η = v ∧ ¬ Y.Br η} : Set Y.H).ncard ≠ 0 := by omega
      obtain ⟨η, hη⟩ := Set.nonempty_of_ncard_ne_zero this
      exact ⟨η, hη.1, hη.2⟩

theorem euler_eq_sum_genus_add_card_halfEdges (Y : GenusWeightedGraph) : Y.eu = ∑ v, (2 * (Y.g v : ℤ) - 2) + Fintype.card Y.H := by
  unfold GenusWeightedGraph.eu GenusWeightedGraph.dg
  simp only [ncard_halfEdges_eq_sum_ite, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp

theorem degree_eq_add_card_bridges (Y : GenusWeightedGraph) (v : Y.V) :
    Y.dg v = Y.dp v + ∑ η, if Y.s η = v ∧ Y.Br η then (1 : ℤ) else 0 := by
  unfold GenusWeightedGraph.dg GenusWeightedGraph.dp
  rw [ncard_halfEdges_eq_sum_ite, ncard_halfEdges_eq_sum_ite]
  have e : ∀ η, (if Y.s η = v then (1 : ℤ) else 0) =
      (if Y.s η = v ∧ ¬ Y.Br η then 1 else 0) + (if Y.s η = v ∧ Y.Br η then 1 else 0) := by
    intro η; by_cases h1 : Y.s η = v <;> by_cases h2 : Y.Br η <;> simp [h1, h2]
  simp only [e, Finset.sum_add_distrib]
  ring_nf

theorem sum_sum_bridge_indicator_eq (Y : GenusWeightedGraph) :
    ∑ v, ∑ η, (if Y.s η = v ∧ Y.Br η then (1 : ℤ) else 0) = ∑ η, if Y.Br η then (1 : ℤ) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : Y.Br η <;> simp [h]

theorem sum_card {α : Type} [Fintype α] (p : α → Prop) :
    (Fintype.card α : ℤ) = Fintype.card {x // p x} + ∑ x, if p x then (0 : ℤ) else 1 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem sum_ne (hF : FlowExistence) {Y : GenusWeightedGraph} (hc : Y.IsConnectedGraph) (he : 0 < Y.eu) : ∃ v, Y.GraphVertexCondition v := by
  by_contra hn'
  have hn : ∀ v, ¬ Y.GraphVertexCondition v := fun v h => hn' ⟨v, h⟩
  have hb : ∀ η, Y.Br η := fun η => by_contra fun h => hn _ (Or.inr ⟨η, rfl, h⟩)
  have hg : ∀ v, Y.g v = 0 := fun v => by
    by_contra h; exact hn v (Or.inl (Nat.pos_of_ne_zero h))
  have h1 := (hF Y ℚ).2.2 hc
  have hz : Submodule.span ℚ {a : Y.H → ℚ | Y.HalfEdgeWeightCondition a} = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro a ha
    funext η
    exact flow_eq_zero_of_bridge hF ha (hb η)
  rw [hz, finrank_bot] at h1
  rw [euler_eq_sum_genus_add_card_halfEdges] at he
  simp [hg] at he
  omega

end ProPGrothendieck.NodalCurveReduction
