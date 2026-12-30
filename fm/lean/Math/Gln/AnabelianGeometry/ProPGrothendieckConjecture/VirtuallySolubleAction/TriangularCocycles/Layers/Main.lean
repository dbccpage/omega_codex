import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Layers.DeepGroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem lb_of (H : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) (pk : OpenLayersHaveFamiliesOnPowers) (zf : OrthogonalIsFixed) (ng : NoMapsAtGeneralPairs) (np : NP) (x1 : X1) : LayerClassClosedUnderCoverings := by
  obtain ⟨-, kp, ks, ke, -, un, -, pe⟩ := H
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m py ym tt X n px hX U le oU
  replace zf := zf p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m py ym tt X n px hX
  replace ng := ng p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m py ym tt X n px hX
  replace np := np p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m py ym tt X n px hX
  replace x1 := x1 p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m py ym tt X n px hX
  replace ke := ke p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace un := un p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace pe := pe p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace pk := pk p Q g a b G₀ p2 hQ h3 h4 h5
  have pl := exists_layerProperties_of_isOpen kp ks p Q g a b G₀ p2 hQ h3 h4 h5
  obtain ⟨⟨s, pd⟩, ey⟩ := (pe Y).2 m py
  have ep := ((pe fun U => pp (Y U)).2 s pd).2
  generalize κ.range = G at *
  have cr : ∀ V : Subgroup Q, IsOpen (V : Set Q) → ∃ O ≤ V, IsOpenCharacteristicSubgroup O := fun V o => exists_characteristic_le_of_isProPSurfaceGroup hQ h3 V o
  have dp : ∀ V ≤ U₀, IsOpen (V : Set Q) → ∃ O d, IsOpenCharacteristicSubgroup O ∧ ∀ O' ≤ O, ∀ d' ≥ d, IsOpenCharacteristicSubgroup O' → lb_D G Y X V O' d' := fun V lV oV => by
    obtain ⟨O₁, d₁, c₁, e₁⟩ := ev_and₂ (ev_and₂ (ev_and₂ (zf V lV oV) (ng V lV oV)) (ev_and₂ (np V lV oV) (x1 V lV oV))) (ev_and₂ (un V lV oV) (py.1.2 V lV oV).1.2)
    obtain ⟨O₂, l₂, c₂⟩ := cr V oV
    refine ⟨O₁ ⊓ O₂, d₁, cr_inf₂ c₁ c₂, fun O' l d' dl c' => ?_⟩
    obtain ⟨⟨⟨z, g'⟩, n', x'⟩, u, st⟩ := e₁ O' (l.trans inf_le_left) d' dl c'
    have lO := l.trans (inf_le_right.trans l₂)
    obtain ⟨nV, -, rV⟩ := (ke V lV oV).2 O' lO c'
    obtain ⟨ρ, eρ, hρ⟩ := rV _ ((dr_le_self d').trans nV)
    have hx := hX V lV oV
    exact ⟨c', lO, ⟨(py.1.2 V lV oV).1.1, (px.1.2 V lV oV).1.1, hx.trans inf_le_left, g', lb_k eρ hρ (hx.trans inf_le_right) z, n',
      holdsOffThinSubset_mono x' fun Ψ _ _ a ψ χ e1 e2 g m => a ψ χ e1 e2 g (hx.trans inf_le_right ψ m)⟩, u, st⟩
  have S : lb_S G U₀ Y X m s := ⟨cr, pk, pl, fun V lV oV => (ke V lV oV).2, py, pd, px.1, fun V lV W h => (ey V lV W h).2, fun V lV W h => (ep V lV W h).2, fun V lV oV => (ym V lV oV).1, ng, dp⟩
  obtain ⟨O, d, c, e⟩ := dp U le oU
  refine ⟨O, d, c, fun O' l d' dl c' => ⟨lb_C G U₀ Y X, inferInstance, pk U oU, (e O' l d' dl c').gn, ⟨U, le, O', d', pk U oU, e O' l d' dl c', oU, rfl⟩, ?_⟩⟩
  rintro _ ⟨V, lV, O₁, d₁, a, D, oV, rfl⟩ ψ hψ
  obtain ⟨W, lW, O₂, d₂, a', D', oW, cv⟩ := covering_of_deep_layers S lV oV a D hψ
  exact ⟨_, ⟨W, lW, O₂, d₂, a', D', oW, rfl⟩, cv⟩
end ProPGrothendieck.VirtuallySolubleAction
