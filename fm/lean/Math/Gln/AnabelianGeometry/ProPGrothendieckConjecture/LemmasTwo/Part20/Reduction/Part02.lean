import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MarkedGraphOfGroups
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def WeightsAtEachPlace : Prop := ForallMarkedExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι, G.TripodAuxCondition X ι
def CurveOrPreservedClass : Prop := ForallMarkedExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ ι, G.TripodAuxCondition X ι → IsLocalCurveAction X ι (CuspGroups₄ X.S) id ∨ ∃ z ∉ ⋃₀ CuspGroups₄ X.S, ClassPreservedAt X ι z
def ClosedLevelForClass : Prop := ForallMarkedExtensions fun p _ _ _ K Ω P _ _ _ _ _ _ _ _ _ X => ∀ ι, ∀ z ∉ ⋃₀ CuspGroups₄ X.S, ClassPreservedAt X ι z → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (T : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q) (O : Subgroup P) (r : O →* Y.Q) (y : O), T.a = Y.a ∧ T.b = Y.b ∧ IsOpen (O : Set P) ∧ Continuous r ∧ Function.Surjective r ∧
  (∀ᶠ e in 𝓝 1, ∃ σ, T.HasCuspExponent σ (cy p K Ω (X.π e)) ∧ ∀ u : O, ∃ v : O, X.j v = e * X.j u * e⁻¹ ∧ r v = σ (r u)) ∧ FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ T) ∧ ClassPreservedAt X ι y.1 ∧ r y ≠ 1
def GraphOfClosedGroup : Prop := SO.ForallSurfaceGroups fun p _ Y => ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι, X.S.a = Y.a → X.S.b = Y.b →
  G.TripodAuxCondition X ι → ∀ y ≠ 1, @ClassPreservedAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ι {} y → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0) (α : E →* MulAut Y.Q), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧ (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) ∧ ∀ v, IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) Subtype.val
theorem motivesGiveCurveAtPlaces_of (sq : SubquotientClaim) (lq : SecondCurveClaim) (vq : LocalDataTransfer) (wq : G.FifthTripodClaim) (wi : WeightsAtEachPlace) (di : CurveOrPreservedClass) (ca : ClosedLevelForClass) (gc : GraphOfClosedGroup) (ne : CurveAtEachPlace.NoEdge₂) : MotivesGiveCurveAtPlaces := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X a b lx ι
  have w := wi p g n K Ω P E X a b lx ι
  refine (di p g n K Ω P E X a b ι w).resolve_right fun ⟨z, z1, z2⟩ => ?_
  obtain ⟨Y, T, O, r, y, e1, e2, o, c, s, ex, cp, ke, y1⟩ := ca p g n K Ω P E X a b ι z z1 z2
  have : Pf Y.Q := {}
  obtain ⟨k, E', _, _, _, X', fd, rfl, q⟩ := sq p g n K Ω P E X a b _ _ _ T O r o c s ex
  have : NumberField k := .of_module_finite K k
  have : IsAlgClosure k Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  obtain ⟨m, G, α, m0, gd, rg, hα, lc⟩ := gc p Y k Ω E' X' ι e1 e2 (wq p g n K Ω P E X a b _ _ _ E' k O X' r fd q ι w) _ y1 ((vq p g n K Ω P E X a b _ _ _ E' k O X' r fd q ι).1 y ke)
  exact ne p Y m G m0 gd rg k Ω E' X' ι α e1 e2 hα (lq p g n K Ω P E X a b _ _ _ E' k O X' r fd q cp lx) lc
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
