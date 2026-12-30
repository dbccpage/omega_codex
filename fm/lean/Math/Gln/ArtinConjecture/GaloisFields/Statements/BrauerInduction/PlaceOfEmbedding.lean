import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.LocalCharacters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterRestrictionTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def PlaceEq : Prop := ∀ (F E : DworkFamily.St.Fld) [NumberField F] [NumberField E] (h : F ≤ E) (v : RamanujanSelberg.Pl F)
  (i : DworkFamily.St.Qb →+* (lf v).Kb) (w w' : RamanujanSelberg.Pl E) (e : LocalCorrespondence.Ext (lf v) (lf w)) (e' : LocalCorrespondence.Ext (lf v) (lf w')),
  (letI := ArtinGalois.alg h; e.Over) → (letI := ArtinGalois.alg h; e'.Over) → RegularReciprocity.St.Over w (e.b.toRingHom.comp i) →
    RegularReciprocity.St.Over w' (e'.b.toRingHom.comp i) → w = w'
def LayerMultJ2 : Prop := ExtMid → ParameterTransportDegreeOne → DecLayer → Lift → EmbUp → EmbConj → RankEq → ConjMult → ResChar → DecComm →
  CharExt → PlaceEq → ArtinGalois.CharacterMultiplicity.LayerMultN
end ArtinGalois.CharacterRestrictionTraces
