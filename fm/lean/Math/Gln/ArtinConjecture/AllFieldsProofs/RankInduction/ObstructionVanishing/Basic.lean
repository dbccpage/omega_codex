import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.JacobianCriterion.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.DerivationOfLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedRing
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

end ArtinAllFieldsProofs.BasePointObstruction
