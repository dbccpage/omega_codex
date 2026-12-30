import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.CorrespondingLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
noncomputable section

theorem exists_vertexGroup_map_eq_conj_of_edges_conj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F F' : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F']
    [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] {g g' n n' k k' : ℕ}
    {α β : Fin g → F} {α' β' : Fin g' → F'} {y : Fin n → F} {y' : Fin n' → F'} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'}
    {κ : F ≃* F'} (hP : ProP p F) (hS : ClosedGroupLevels.IsClosedProPSurfacePresentation p α β y) (hS' : ClosedGroupLevels.IsClosedProPSurfacePresentation p α' β' y') (hG : G.Good p y g)
    (hG' : G'.Good p y' g') (hκ : Continuous κ) (he : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (κ (G.c e)))
    (he' : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (κ (G.c e))) (v : Fin (G.r + 1)) :
    ∃ (w : Fin (G'.r + 1)) (f : F'), (G.D v).map κ.toMonoidHom = cj f (G'.D w) := by
  obtain ⟨rfl, h⟩ := hS
  obtain ⟨rfl, h'⟩ := hS'
  obtain rfl : y = NodalSurfaceGroup.nl F := funext fun j => j.elim0
  obtain rfl : y' = NodalSurfaceGroup.nl F' := funext fun j => j.elim0
  obtain ⟨u, I, f, hf, -⟩ := NodalSurfaceGroup.nodal_tree_functoriality p hp F g _ _ F' g' _ _ k k' G G' κ hP h h' hG hG' hκ he he'
  refine ⟨I.σ v, f v, ?_⟩
  ext a
  obtain ⟨a, rfl⟩ := κ.surjective a
  rw [NodalCurveGraphOfGroups.st_map_mem, mem_cj_iff, hf]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
