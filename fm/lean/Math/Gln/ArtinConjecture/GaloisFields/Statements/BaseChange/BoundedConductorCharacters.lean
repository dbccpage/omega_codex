import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.BoundedConductorCharacters
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (WD)
def ChrFin : Prop := AllL fun _ ε _ => ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (c : ℕ), ∃ (k : ℕ) (χ : Fin k → WD y 1),
  ∀ V : WD y 1, CondLe ε D V c → ∃ i, UTw (χ i) V
def NChrFin : Prop := LocalCorrespondence.LLC → LocalGlobalInputs.Lent2 → DeligneLocalConstants.Loc → EL.WDb → ChrFin
end ArtinGalois.BoundedConductorCharacters
