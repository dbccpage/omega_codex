import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.RootsOfUnity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.UnbrokenSameClassProof
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem core (C : Const p) (w : ℕ) (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p)
    (hK : Plain 𝒦) (hπ : IsUnifL 𝒦 π) (h5 : CompatibleRootsHypotheses 𝒦 π x) (hM : IsPlainTowerUnion 𝒦 π x M) (hU : ContainsPrimeToPRoots M) (hD : Dense5 x M)
    (V V' : PadicHodge.LRep p C.N) (hV : Unbroken C w 𝒦 V) (hV' : Unbroken C w 𝒦 V')
    (lV : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val)) (lV' : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V' s).val)) :
    ConnectsWithin M V V' :=
  coreJoin C w 𝒦 π x M hK hπ h5 hM hU hD V V' hV hV' lV lV'

end ArtinAllFieldsProofs.PotentialDiagonalisability
