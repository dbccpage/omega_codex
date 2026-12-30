import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
namespace ArtinAllFields.EF.MC
open Pat (OO)

@[simps] noncomputable def FieldChoices.kind {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔨 : GlobalChoices₂ D.B} {𝔫 : Sh.Num D.K} (𝔬 : FieldChoices 𝔨 𝔫) (W : Type) [CommRing W] [IsScal p W] [Ints p W]
    (dual : Bool) : LocalAtP.Kind (OO W) D := ⟨dual, 𝔨.s, (const W (OO W)).comp Ints.unr, 𝔬.X⟩

end ArtinAllFields.EF.MC
