import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.Or
def MassUniqueness : Prop := ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.MassUniq
def XThC : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC
end ArtinGalois.AutomorphicHeckeAnalysis.Or
