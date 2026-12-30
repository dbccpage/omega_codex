import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ChainFields.Basic
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem fields (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p) (hK : Plain 𝒦) (hM : IsPlainTowerUnion 𝒦 π x M)
    (V V' : PadicHodge.LRep p n) (hR : ArtinAllFieldsProofs.PotentialDiagonalisability.ConnectsWithin M V V') :
    ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ 𝒦' ≤ M ∧ RelOn 𝒦'.fixingSubgroup V V' := by
  obtain ⟨H, hH, hchain⟩ := ArtinAllFieldsProofs.ChainFixedFields.chain M V V' hR
  obtain ⟨𝒦', hT, hP, hle, hG⟩ := ArtinAllFieldsProofs.ChainFixedFields.field_in 𝒦 π x M hM H hH
  exact ⟨𝒦', hT, hP, hle, hchain _ (ArtinAllFieldsProofs.ChainFixedFields.isOpen_fix 𝒦' hP.fd) hG⟩

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
