import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def ConductorRestrictionDegreeOne : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y), e.deg = 1 → ∀ (n : ℕ) (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n),
  LocalCorrespondence.WD.IsRes e V U → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V
def ConductorRestrictionOfLanglands : Prop := LocalCorrespondence.LLC → WeilDeligneDictionary.Conductors → IsArtinConductorExponent → ConductorRestrictionDegreeOne
end ArtinGalois.BaseChangeLemmaOfInputs
