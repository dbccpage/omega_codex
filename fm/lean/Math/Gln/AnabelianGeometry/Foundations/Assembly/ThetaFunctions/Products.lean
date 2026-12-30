import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.Valuations.FieldSpecialization.FiniteOnSet

namespace PadicSections
namespace G
namespace Products₂

open ThetaVarieties

theorem c0 : C0 := c0_of
theorem nt : ThetaVarieties.ThetaFunctionFirstStatement := thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0
theorem s0a : S0a := s0a_of nt
theorem s0b : S0b := s0b_of nt
theorem s0c : S0c := s0c_of c0 nt
theorem s0d : S0d := s0d_of nt
theorem dv : ThetaVarieties.Dv := thetaFunctionSecondStatement_of c0
theorem ds : ThetaFunctionThirdStatement := ThetaSeparableDescent.thetaDescent_of_section_statements s0a s0b s0c s0d dv c0
theorem s2 : ThetaVarieties.S2 := WeilPairingProperties.s2_of s0c dv ds
theorem s3 : S3 := s3_of ds s2 s0c s0d dv
theorem ps : ThetaFunctionFourthStatement := ps_of s0a s0c dv s3
theorem cn : ThetaVarieties.ThetaFunctionFifthStatement := thetaFunctionFifthStatement_of_second_fourth dv s0a s0b ps s3
theorem s1 : ThetaVarieties.S1 := s1_of s0a s0b s0c s0d dv s3 placeDivisorThirteenthStatement_holds
theorem thetaProductStatement_holds : ThetaProductStatement := ThetaVarieties.ThetaProductStructure.thetaProductStatement_of_fourth ps s0a s0b

end Products₂
end G
end PadicSections
