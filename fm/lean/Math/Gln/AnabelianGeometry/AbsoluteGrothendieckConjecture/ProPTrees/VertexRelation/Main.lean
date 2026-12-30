import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.CoefficientInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.LevelRelationReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RelationDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RelationDescent.VertexRelation
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexRelation_of_existsRepresentatives (hD : ConnectingMapJumps p) (hU : CrossingHomNeZero p) (hPr : PrimitivityStatement p) (hL : TreeForOpenNormalSubgroup p)
    (hR : ExistsRepresentatives p) : RelationStatement p := by
  intro hp F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hRed hN R r ωs xs hRp
  obtain ⟨W, hWn, hWo, hprim⟩ := hPr F g a b k c hP hS (fun s => (hM s).1)
  haveI := hWn
  obtain ⟨k', y, η, hη, hy, hTW, hNW⟩ := hL F g a b k c V o t hP hS hT hM hRed hN W hWn hWo
  have hLift := AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.modPHomLiftsToPadicInt_holds p
  obtain ⟨U, hrel, huniq⟩ := vertexRelation_on_systems p (jumpRelationUnitCoeffsUnique_of_connectingMapJumps p hD hU hLift) hLift AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.procyclicInterSubgroup_holds hR
    hP hS hT hWo hprim y η hη hy hTW hNW
  have hinv := coeff_eq_of_class_eq p hp (AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.root_main p) hP hWo hT hη U hrel huniq
  exact AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelationFromLevel.jumpRelationFromFiniteLevel_holds p F k c V o t hP hT W hWo k' y η hη U hrel hinv R r ωs xs hRp
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
