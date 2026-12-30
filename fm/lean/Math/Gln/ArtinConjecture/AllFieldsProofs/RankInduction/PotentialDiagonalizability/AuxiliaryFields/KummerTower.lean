import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTower.Main
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem kummer (𝒦 : PField p) (h : Plain 𝒦) (π : PadicAlgCl p) (hπ : IsUnifL 𝒦 π) (x : PadicHodge.Fl p)
    (hx : ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) : KPlainAt 𝒦 x :=
  ArtinAllFieldsProofs.KummerGaloisDescent.kummerPlain 𝒦 h π hπ x hx

end ArtinAllFieldsProofs.PotentialDiagonalisability
