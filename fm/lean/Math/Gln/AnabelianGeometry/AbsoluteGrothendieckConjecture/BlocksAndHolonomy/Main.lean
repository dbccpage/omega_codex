import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleModuleClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleFactors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SemidirectHolonomy.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.MeromorphicFunctions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.AdmissiblePlane.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FixedElements.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Coordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Tower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.GradedLattices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BoundedPrimitives.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Conclusion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Levels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Automorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.HolonomyAtLevel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.HolonomyArgument.Main

namespace AbsoluteGrothendieck.HolonomyTower
variable (p : ℕ) [Fact p.Prime]

theorem twistsAndConjugatesExist_holds : TwistsAndConjugatesExist := SimpleObjectsUpToShift.twistsAndConjugatesExist_holds₂
theorem subquotientProperties_holds : SubquotientProperties := IsSubquotientOf.subquotientProperties_of_count
theorem subquotientTransport_holds : SubquotientTransport := SimpleObjectsUpToShift.subquotientTransport_holds₂
theorem simpleFactorDescent_holds : SimpleFactorDescent := Desc.simpleFactorDescent_of_subquotientTransport subquotientProperties_holds subquotientTransport_holds
theorem genericPointBlockLemma_holds₂ : GenericPointBlockLemma := IsSubquotientOf.genericPointBlockLemma_holds
theorem invariantBlockHolonomy_holds : InvariantBlockHolonomy := Holo.ho_main
theorem classOrbitHolonomy_holds : ClassOrbitHolonomy := SemidirectHolonomy.classOrbitHolonomy_holds₂
theorem residueFieldExists_holds : ResidueFieldExists p := Rg.residueFieldExists_of_prime p
theorem localRingsAtZero_holds₂ : LocalRingsAtZero p := MeromorphicLocalRing.localRingsAtZero_holds p
theorem pointsAreTangentData_holds : PointsAreTangentData p := Nice.pointsAreTangentData_holds₂
theorem isometryFixedField_holds : IsometryFixedField p := Fix.isometryFixedField_holds₂
theorem blockCoordinatesExist_holds₂ : BlockCoordinatesExist p := EigenbasisCoordinates.blockCoordinatesExist_holds
theorem weightNumberNu_holds₂ : WeightNumberNu := EigenbasisCoordinates.weightNumberNu_holds
theorem blockLatticeExists_holds : BlockLatticeExists p := LocalLattice.blockLatticeExists_holds₂ p
theorem integralityCriterion_holds₂ : IntegralityStatement p := Int.integralityCriterion_holds₃ p
theorem reductionToTower_holds : ReductionToTower p := Tow.tw_main p
theorem gradedStableLatticeExists_holds : GradedStableLatticeExists p := Lat.lt_main p
theorem boundedPrimitivesSeparation_holds : BoundedPrimitivesSeparation p := BoundedPrimitives₂.boundedPrimitivesSeparation_holds₃ p
theorem notFiniteExponentAction_holds : NotFiniteExponentAction p := End.notFiniteExponentAction_holds₃
theorem classesNearLevelFields_holds : ClassesNearLevelFields p := HolonomyLevels₂.classesNearLevelFields_holds₃ p
theorem linePlaneAutomorphisms_holds : LinePlaneAutomorphisms p := Iso.is_main
theorem holonomyAtOneLevel_holds : HolonomyAtOneLevel p := HolonomyAtLevel.hc_main

theorem simpleObjectsUpToTwist_of_classesOnLine_of_baseExtension : T0.ClassesStatement p → T0.ThickLeafAuxiliaryLemma p → T0.SimpleObjectsUpToTwist p :=
  PlaneBlocks.blockAssembly_holds p twistsAndConjugatesExist_holds subquotientProperties_holds subquotientTransport_holds simpleFactorDescent_holds genericPointBlockLemma_holds₂ (residueFieldExists_holds p) (localRingsAtZero_holds₂ p) (pointsAreTangentData_holds p) (isometryFixedField_holds p) (blockCoordinatesExist_holds₂ p)
    weightNumberNu_holds₂ (blockLatticeExists_holds p) (integralityCriterion_holds₂ p)

theorem holonomyAssembly_of_weightOneOccurs₂ : T0.WeightOneOccurs p → T0.HolonomyAssembly p :=
  HolonomyArgument.holonomyArgumentAssembly_of_oneLevel (holonomyAtOneLevel_holds p) classOrbitHolonomy_holds invariantBlockHolonomy_holds (reductionToTower_holds p) (gradedStableLatticeExists_holds p) (boundedPrimitivesSeparation_holds p) (notFiniteExponentAction_holds p) (classesNearLevelFields_holds p) (linePlaneAutomorphisms_holds p)

theorem noNegativeWeightWithLift_of_splitting_of_baseExtension (hE : T0.ThickLeafModulesExist p) (hL : T0.EigenbasisWeightCount p) (hT : T0.TwistedConjugationAction p) (hSh : T0.SeparatedSubgroupShrinking p) (hP : T0.WeightOneOccurs p)
    (hS : T0.ThickLeafTheorem p) (hC : T0.ClassesStatement p) (hB : T0.BaseChangeStatement p) (hD : T0.ThickLeafPointLemma p) (hX : T0.ThickLeafAuxiliaryLemma p) :
    T0.NoNegativeWeightWithLift p := holonomyAssembly_of_weightOneOccurs₂ p hP hE hL hT hSh hS hC hB hD (simpleObjectsUpToTwist_of_classesOnLine_of_baseExtension p hC hX)

end AbsoluteGrothendieck.HolonomyTower
