import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.NonUnipotence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.InertialCommutator
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.EqualizerField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.FrobeniusOnRootsOfUnity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.TwoSidedComposition
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.CommutatorCentralizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.RankBound
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem weilCommutatorData_of_unipotentTwist (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (hG4 : G4) (hN1 : N1) (hW2 : W2) (hU4 : U4) (hU5 : U5) (hK1 : K1) (hIL : CoverLatticeStatement)
    (hC3 : C3) (hBd : Bd) (hL1 : UnipotentTwistProperty) : WeilCommutatorNotUnipotent :=
  weilCommutatorData_of_commutatorNotUnipotent (galoisMulMemWeilNeg_isAwayFromConstantTerms hG0 isometryFrobeniusPowerOnRootsOfUnity_holds)
    (commutatorNotUnipotent_isAwayFromConstantTerms LtL_nuA (commutatorInertial_holds hN1 hW2 hG4) (LtL_nuI hU4 hK1 PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds) (commutatorTwistNotUnipotent_of_unipotentTwistProperty hIL hL1)
      (coverActionData_of_parts hU4 hU5 hN1) (latticeSpanRankBound_of_parts hC3 hBd hG4 hU4 hK1 PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds)) hG4

end PadicSections.G.LocalCurveModels
