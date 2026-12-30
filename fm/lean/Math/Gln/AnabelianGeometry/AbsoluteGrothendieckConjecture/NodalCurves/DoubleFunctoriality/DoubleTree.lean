import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleConnected
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexEdges
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleUniversalProperty

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {k n G0 g : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} {A B : Fin G0 → (⊤ : Subgroup D)} {i i' : F →* D}
  {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem exists_doubleGraph_tree (hPT : PT_Cut p) (hD : Dbl p x A B i i' r t c0) (hG : G.Good p x g) (hn : 1 ≤ n)
    (dj : Fin n → F) (hdj : ∀ l, dj l * G.y (Sum.inr l) * (dj l)⁻¹ = x l) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V) (_ : TotallyDisconnectedSpace V)
      (_ : MulAction D V) (_ : ContinuousSMul D V) (o tt : procyclicCosetSpace (doubleGraphTargetGenerator G i i') → V)
      (w : Fin (G.r + 1 + (G.r + 1)) → V), isProfiniteTreeModP p (doubleGraphTargetGenerator G i i') V o tt ∧
      (∀ v, stabilizer D (w v) = doubleVertexGroup G i i' v) ∧ (∀ a : V, ∃ v, ∃ f : D, f • w v = a) ∧
      ∀ e, o (baseEdge (doubleGraphTargetGenerator G i i') e) = doubleGraphEdgeElement G i i' t dj e • w (doubleGraphEdgeOrigin G e) ∧
        tt (baseEdge (doubleGraphTargetGenerator G i i') e) = w (doubleGraphEdgeTarget G e) := by
  obtain ⟨V, i1, i2, i3, i4, i5, i6, o, tt, w, hT, hst, hsurj, -, hoe⟩ := hPT D _ _ (doubleVertexGroup G i i') (doubleGraphEdgeOrigin G)
    (doubleGraphEdgeTarget G) (doubleGraphOriginGenerator G i i') (doubleGraphTargetGenerator G i i') (doubleGraphEdgeElement G i i' t dj) (doubleGraphOriginGenerator_mem G i i') (doubleGraphTargetGenerator_mem G i i') hD.1
    (isClosed_doubleVertexGroup hD.2.2.1 hD.2.2.2.1 (fun v => (hG.1.1 v).1))
    (doubleGraph_edge_relation G i i' hG.1.2.1 t dj hdj hD.2.2.2.2.2.2.2.2.1) (doubleGraph_exists_edge_at_vertex hG.2.2.1 hn)
    (doubleGraph_connected hD hG.2.2.1 dj) (doubleGraph_universal_property hD hG.2.2.2.2.1 dj hdj)
  exact ⟨V, i1, i2, i3, i4, i5, i6, o, tt, w, hT, hst, hsurj, hoe⟩
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
