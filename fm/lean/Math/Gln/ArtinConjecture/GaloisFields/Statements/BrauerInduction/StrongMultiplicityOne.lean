import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.PlaceOfEmbedding
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterRestrictionTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def SameFamL : Prop := AllL fun _ _ r => ∀ (E : DworkFamily.St.Fld) [NumberField E] (S S' : RamanujanSelberg.RealIsobaricSum E) (ψ ψ' : Fam E),
  IsSum S → IsSum S' → EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S') → OfSum r S ψ → OfSum r S' ψ' →
    ∃ h : ψ.n = ψ'.n, ∀ v, (h ▸ ψ.fin v : LocalCorrespondence.WD (lf v) ψ'.n).Iso (ψ'.fin v)
def LayerMultJ3 : Prop := ExtMid → ParameterTransportDegreeOne → DecLayer → Lift → EmbUp → EmbConj → RankEq → ConjMult → ResChar → DecComm →
  CharExt → PlaceEq → SameFamL → ArtinGalois.CharacterMultiplicity.LayerMultN
def SameFamN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → SameFamL
end ArtinGalois.CharacterRestrictionTraces
