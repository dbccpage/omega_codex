import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sp
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

def SpectralFinitenessCM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ), 0 < N → Adm Sg F →
  ∃ J φ a, EigDec Sg F J φ a

def FinitenessOfBrumleyThornerZaman : Prop := ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → WeilDeligneDictionary.Conductors → ArtinGalois.BaseChangeLemmaOfInputs.FormOps →
  ArtinGalois.BaseChangeLemmaOfInputs.CenInf → SpectralFinitenessCM
def JSpec : Prop := ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaHasInfinitesimalCharacter → SpectralFinitenessCM → ThetaComponentMemFamily → ThC → ArtinGalois.BaseChangeLemmaOfInputs.SpectralSideOfCentralCharacter
def XCc : Prop := ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaCuspidality ∧ (ArtinGalois.AutomorphicHeckeAnalysis.Sq.Bd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThetaHasInfinitesimalCharacter → ThetaTranslateAdmissible)
def XProj1 : Prop := ThC → ThetaTranslateAdmissible → SpectralFinitenessCM → ThetaComponentMemFamily → ArtinGalois.AutomorphicHeckeAnalysis.Mt.IsotypicProjectionAllowingZero
end ArtinGalois.AutomorphicHeckeAnalysis.Sp
