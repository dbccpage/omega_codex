import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Part04
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Part03
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem sectionModuleEquations_holds (hL1 : L1) (hL3 : L3) : SectionModuleEquations :=
  sectionModuleEquations_of_parts systemRowsInSubring_holds seriesCombinationFree_holds (sectionModuleIsRowSystem_holds hL3) seriesCombinationSurjective_holds (combinationCoeffsLinearForms_holds hL1 hL3) (evaluatedRowsCutOutSections_holds hL1 hL3)
end PadicSections.G.LocalCurveModels.Q
