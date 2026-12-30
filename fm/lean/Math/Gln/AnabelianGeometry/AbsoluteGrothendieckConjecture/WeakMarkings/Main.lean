import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchedTower.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CyclotomicCharacter.LocalTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CyclotomicCharacter.CurveGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CyclotomicCharacter.ExtensionExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.NodalSurfaceGroups.Main

namespace AbsoluteGrothendieck.WeakMarkings
variable (p : ℕ) [Fact p.Prime]

theorem towerHasBranchPoint_holds : U.L1.TowerHasBranchPoint p := U.BranchedTower.towerHasBranchPoint_holds₄ p
theorem weakMarkings_SplT : U.BranchPointGivesCyclotomic p := U.BranchPointCharacter.branchPointGivesCyclotomic_holds p
theorem weakMarkings_LocS : U.CyclotomicNearOneOfManyCusps p 1 := U.CuspReduction.two_cusps_to_one_reduction p (U.cyclotomicNearOneOfManyCusps_two p (U.CrossedProductTowers.galoisTheoryStatement_holds₃ p) (towerHasBranchPoint_holds p) (weakMarkings_SplT p))
theorem weakHypothesesSuffice_holds₂ : WeakStatement p := CrossedProductReduction.weakHypothesesSuffice_of_local_section p (weakMarkings_LocS p)
theorem weakMarkingLocalTheorem_holds : WeakMarkingLocalTheorem p := CyclotomicCharacter₂.wt_top p (weakHypothesesSuffice_holds₂ p)
theorem weakMarkingCharacterEqChi_holds : WeakMarkingCharacterEqChi p := CyclotomicCharacter₂.wt_all p (weakMarkingLocalTheorem_holds p)
theorem weakMarkingExtensionExists_holds : WeakMarkingExtensionExists p := CyclotomicCharacter₂.wt_inst p
theorem nodeGivesChiOnH2_holds : NodeGivesChiOnH2 p := VertexStabilisers.nodeGivesChiOnH2_of_weakHypothesesSuffice p (weakHypothesesSuffice_holds₂ p)
theorem weightsNodeGiveCircle_holds : WeightsNodeGiveCircle p := VertexStabilisers.weightsNodeGiveCircle_of_nodeGivesChiOnH2 p (nodeGivesChiOnH2_holds p)
theorem nodalTheoremFromNode_holds : NodalTheoremFromNode p := VertexStabilisers.nodalTheoremFromNode_of_weightsNodeGiveCircle p (weightsNodeGiveCircle_holds p)
theorem nodalTheoremProfinite_holds₂ : NodalTheoremProfinite p := NodalSurfaceGroups.profinite_nodal_theorem_of_chi_on_h2 (nodeGivesChiOnH2_holds p)
theorem smoothXorGraphFromWeights_holds : CharacterOnH2FromWeights.SmoothXorGraphFromWeights p := NodalSurfaceGroups.smoothXorGraphFromWeights_of_nodeGivesChiOnH2 (nodeGivesChiOnH2_holds p)

end AbsoluteGrothendieck.WeakMarkings
