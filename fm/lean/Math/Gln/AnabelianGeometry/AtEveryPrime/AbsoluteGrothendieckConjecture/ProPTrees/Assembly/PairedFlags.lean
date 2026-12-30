import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.PairedFlags
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.PairedFlagStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem actsOnReducedProPTree_of_existsTreeNoPartCoboundary_atEveryPrime (hTD : ExistsTreeNoPartCoboundary p) (hR : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) : ActsOnReducedProPTreeAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g a b k c H hk
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, hRd, hN⟩ := hTD F g a b k c H
  obtain ⟨R, r, ωs, xs, hRe⟩ := hR F k c V o t hT
  exact ⟨V, _, inferInstance, inferInstance, inferInstance, _, inferInstance, o, t, hT, hRd, R, r, ωs, xs,
    hRe, hV hp F g a b k c V o t H hk hT hRd hN R r ωs xs hRe⟩

end

end AbsoluteGrothendieck.ProPTreeDecomposition.Top
