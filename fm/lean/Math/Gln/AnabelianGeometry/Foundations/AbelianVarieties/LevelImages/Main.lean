import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ReductionToNormalisedValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.Finiteness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.EigenspaceIrreducible
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.QuadraticMultiplier
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Main
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairing.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints
import Gln.AnabelianGeometry.Foundations.Valuations.FieldSpecialization.FiniteOnSet
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem finite_equations_cut_out_level_images (hDG : PadicSections.G.DegreeBoundStatements.RatioMovedByRootOfUnity) : LevelImagesFinitelyManyEquations := by
  have hNt : ThetaFunctionFirstStatement := thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0_of
  have hS0a : S0a := s0a_of hNt
  have hS0b : S0b := s0b_of hNt
  have hS0c : S0c := s0c_of c0_of hNt
  have hS0d : S0d := s0d_of hNt
  have hDv : Dv := thetaFunctionSecondStatement_of c0_of
  have hDs : ThetaFunctionThirdStatement := PadicSections.G.ThetaSeparableDescent.thetaDescent_of_section_statements hS0a hS0b hS0c hS0d hDv c0_of
  have hS2 : S2 := PadicSections.G.WeilPairingProperties.s2_of hS0c hDv hDs
  have hS3 : S3 := s3_of hDs hS2 hS0c hS0d hDv
  have hPs : ThetaFunctionFourthStatement := ps_of hS0a hS0c hDv hS3
  have hCn : ThetaFunctionFifthStatement := thetaFunctionFifthStatement_of_second_fourth hDv hS0a hS0b hPs hS3
  have hS1 : S1 := s1_of hS0a hS0b hS0c hS0d hDv hS3 placeDivisorThirteenthStatement_holds
  have hS4 : S4 := s4_of c0_of hS0c hS0d hS3 hDv
  have hQq : Qq := thetaMultiplier_quadratic_and_normalisingRoot_affine
  have hF1 : F1 := f1_of c0_of hS0c hS0d hS2 hS3 hDv hCn
  have hF2 : F2 := f2_of hS0c hS1 hS2 hS3 hS4 hDv hCn
  have hF3 : F3 := f3_of hS0a hS0b hS0c hS0d hS2 hS3 hDv hCn
  have hNm : NormalisedThetaValuesBounded := lFunctionRoots_of_theta_inputs hQq c0_of hS0a hS3 hDv
  have hSv : Sv := thetaRatiosSeparable_of hQq
  have hVal := PadicSections.G.Finiteness₂.normalised_values_finite_of_degree_bound (PadicSections.G.ValueRatioDegreeBoundAssembly.valueRatioDegreeBound_of placeDivisorTenthStatement_holds hSv hDG) hNm PadicSections.G.NorthcottFunctionField.compatibleSystemConstruction_holds₂ hQq
  exact PadicSections.G.ReductionToNormalisedValues.Fw_of_finite_normalised_values hF1 hF2 hF3 z1_holds hVal

end PadicSections.G.ZarhinThetaJacobians
