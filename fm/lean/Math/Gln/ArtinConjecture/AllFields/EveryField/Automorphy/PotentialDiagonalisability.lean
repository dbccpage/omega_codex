import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Main
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] (C : Const p) (w : ℕ)

theorem plainPotentiallyDiagonalisable_holds₂ : PlainPotentiallyDiagonalisable C w := ArtinAllFieldsProofs.PotentialDiagonalisability.plainPotentiallyDiagonalisable_holds C w

end ArtinAllFields.EF.EveryFieldAutomorphy
