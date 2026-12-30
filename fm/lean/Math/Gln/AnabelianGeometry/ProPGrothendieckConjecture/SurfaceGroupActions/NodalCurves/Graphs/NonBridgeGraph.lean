import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.BridgeCount

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

abbrev sum_Y (Y : GenusWeightedGraph) : GenusWeightedGraph where
  V := {v // Y.GraphVertexCondition v}
  H := {η // ¬ Y.Br η}
  s η := ⟨Y.s η.1, Or.inr ⟨η.1, rfl, η.2⟩⟩
  ι η := ⟨Y.ι η.1, fun h => η.2 (br_of_br_iota h)⟩
  inv η := ⟨Subtype.ext (Y.inv η.1).1, fun h => (Y.inv η.1).2 (congrArg Subtype.val h)⟩
  g v := Y.g v.1

theorem nonBridgeGraph_connected {Y : GenusWeightedGraph} (hq : Y.IsConnectedWithoutBridges) (v₀ : Y.V) (h₀ : Y.GraphVertexCondition v₀) : (sum_Y Y).IsConnectedGraph := by
  refine ⟨⟨⟨v₀, h₀⟩⟩, fun φ hφ v w hv => ?_⟩
  let ψ : Y.V → Prop := fun x => ∃ h : Y.GraphVertexCondition x, φ ⟨x, h⟩
  have key := hq ψ (fun η hb hx => ⟨Or.inr ⟨Y.ι η, rfl, fun h => hb (br_of_br_iota h)⟩,
    hφ ⟨η, hb⟩ hx.2⟩) v.1 w.1 v.2 w.2 ⟨v.2, hv⟩
  obtain ⟨_, hw⟩ := key
  exact hw

theorem sum_fib {Y : GenusWeightedGraph} (f : Y.H → ℚ) (hf : ∀ η, Y.Br η → f η = 0) (v : (sum_Y Y).V) :
    ∑ η with Y.s η = v.1, f η = ∑ η : (sum_Y Y).H with (sum_Y Y).s η = v, f η.1 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun η => ¬ Y.Br η)
    (fun η => if Y.s η = v.1 then f η else 0)
  have h2 : ∑ η : {η : Y.H // ¬ ¬ Y.Br η}, (if Y.s η.1 = v.1 then f η.1 else 0) = 0 :=
    Finset.sum_eq_zero fun η _ => by simp [hf η.1 (not_not.1 η.2)]
  rw [← hs, h2, add_zero]
  refine Finset.sum_congr rfl fun η _ => ?_
  have e : ((sum_Y Y).s η = v) ↔ Y.s η.1 = v.1 := Subtype.ext_iff
  simp only [e]

def sum_ext (Y : GenusWeightedGraph) : ((sum_Y Y).H → ℚ) →ₗ[ℚ] (Y.H → ℚ) where
  toFun a η := if h : Y.Br η then 0 else a ⟨η, h⟩
  map_add' a b := by ext η; by_cases h : Y.Br η <;> simp [h]
  map_smul' c a := by ext η; by_cases h : Y.Br η <;> simp [h]

theorem sum_ext_val {Y : GenusWeightedGraph} (a : (sum_Y Y).H → ℚ) (η : (sum_Y Y).H) : sum_ext Y a η.1 = a η := by
  simp [sum_ext, η.2]

theorem extension_eq_zero_of_bridge {Y : GenusWeightedGraph} (a : (sum_Y Y).H → ℚ) {η : Y.H} (h : Y.Br η) : sum_ext Y a η = 0 := by
  simp [sum_ext, h]

theorem sum_ext_inj (Y : GenusWeightedGraph) : Function.Injective (sum_ext Y) := by
  intro a b hab
  funext η
  have := congrFun hab η.1
  rwa [sum_ext_val, sum_ext_val] at this

theorem sum_img (hF : FlowExistence) (Y : GenusWeightedGraph) :
    (sum_ext Y) '' {a | (sum_Y Y).HalfEdgeWeightCondition a} = {a | Y.HalfEdgeWeightCondition a} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun η => ?_, fun v => ?_⟩
    · by_cases hb : Y.Br η
      · rw [extension_eq_zero_of_bridge a hb, extension_eq_zero_of_bridge a ((bridge_reverse_iff η).2 hb), neg_zero]
      · have e1 : sum_ext Y a (Y.ι η) = a ((sum_Y Y).ι ⟨η, hb⟩) := sum_ext_val a ((sum_Y Y).ι ⟨η, hb⟩)
        have e2 : sum_ext Y a η = a ⟨η, hb⟩ := sum_ext_val a ⟨η, hb⟩
        rw [e1, e2]
        exact ha.1 ⟨η, hb⟩
    · by_cases hv : Y.GraphVertexCondition v
      · refine (sum_fib (sum_ext Y a) (fun η h => extension_eq_zero_of_bridge a h) ⟨v, hv⟩).trans ?_
        convert (Finset.sum_congr rfl fun η _ => sum_ext_val a η).trans (ha.2 ⟨v, hv⟩)
      · refine Finset.sum_eq_zero fun η hη => extension_eq_zero_of_bridge a ?_
        by_contra hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
        exact hv (Or.inr ⟨η, hη, hb⟩)
  · intro hb
    refine ⟨fun η => b η.1, ⟨fun η => hb.1 η.1, fun v => ?_⟩, ?_⟩
    · have := sum_fib b (fun η h => flow_eq_zero_of_bridge hF hb h) v
      rw [hb.2 v.1] at this
      convert this.symm
    · funext η
      by_cases h : Y.Br η
      · rw [extension_eq_zero_of_bridge _ h, flow_eq_zero_of_bridge hF hb h]
      · exact sum_ext_val (Y := Y) (fun η => b η.1) ⟨η, h⟩

theorem sum_rank (hF : FlowExistence) (Y : GenusWeightedGraph) :
    Module.finrank ℚ (Submodule.span ℚ {a : Y.H → ℚ | Y.HalfEdgeWeightCondition a}) =
      Module.finrank ℚ (Submodule.span ℚ {a : (sum_Y Y).H → ℚ | (sum_Y Y).HalfEdgeWeightCondition a}) := by
  rw [← sum_img hF Y, ← Submodule.map_span]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (sum_ext_inj Y) _)).symm

theorem sum_count (hF : FlowExistence) {Y : GenusWeightedGraph} (hc : Y.IsConnectedGraph) (hq : Y.IsConnectedWithoutBridges) {v₀ : Y.V} (h₀ : Y.GraphVertexCondition v₀) :
    (∑ η : Y.H, if Y.Br η then (1 : ℤ) else 0) = 2 * ∑ v : Y.V, if Y.GraphVertexCondition v then (0 : ℤ) else 1 := by
  have h1 := (hF Y ℚ).2.2 hc
  have h2 := (hF (sum_Y Y) ℚ).2.2 (nonBridgeGraph_connected hq v₀ h₀)
  rw [← sum_rank hF Y] at h2
  have eH : (Fintype.card Y.H : ℤ) = Fintype.card {η : Y.H // ¬ Y.Br η} + ∑ η, if Y.Br η then (1 : ℤ) else 0 := by
    convert sum_card (α := Y.H) (fun η => ¬ Y.Br η) using 2
    · congr
      exact Subsingleton.elim _ _
    · exact Finset.sum_congr rfl fun η _ => by by_cases h : Y.Br η <;> simp [h]
  have eV : (Fintype.card Y.V : ℤ) = Fintype.card {v : Y.V // Y.GraphVertexCondition v} + ∑ v, if Y.GraphVertexCondition v then (0 : ℤ) else 1 := by
    convert sum_card (α := Y.V) (fun v => Y.GraphVertexCondition v) using 2
  have cH : Fintype.card (sum_Y Y).H = Fintype.card {η : Y.H // ¬ Y.Br η} := Fintype.card_congr (Equiv.refl _)
  have cV : Fintype.card (sum_Y Y).V = Fintype.card {v : Y.V // Y.GraphVertexCondition v} := Fintype.card_congr (Equiv.refl _)
  rw [cH, cV] at h2
  have h1' := congrArg (Nat.cast : ℕ → ℤ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast at h1' h2'
  linarith

end ProPGrothendieck.NodalCurveReduction
