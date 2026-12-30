import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sy
def YPsiP : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.ComplexPlaceCharacterProperties
def YPsiUnrP : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.PsiUnrP
def AdelicConjugationOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.ConjugationOnAdelicComponents
def ComparisonSplitOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.AdelicBoundsOfSplitLocalBounds
def ComparisonOutsideInertOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.AdelicOfLocalInertOutsideS
def ComparisonOutsideSplitOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sx.ComparisonOutsideSplitCentral
end ArtinGalois.AutomorphicHeckeAnalysis.Sy
