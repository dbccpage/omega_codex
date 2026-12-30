import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.LocalTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O]

def twFrac {ι : Type} [Fintype ι] [DecidableEq ι] (ρ₀ : MatRep F.G ι O) (χ' : F.G →* Oˣ) : MatRep F.G ι (FractionRing O) :=
  (ρ₀.map (algebraMap O (FractionRing O))).twist ((Units.map (algebraMap O (FractionRing O)).toMonoidHom).comp χ'⁻¹)

end ArtinAllFieldsProofs.CharacterZeros
