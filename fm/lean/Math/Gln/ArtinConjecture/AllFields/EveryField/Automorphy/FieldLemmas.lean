import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Existence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Density
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem lemma5 : Lemma5 (p := p) := fun 𝒦 π x h =>
  let ⟨M, hM, hE⟩ := exists_M 𝒦 π x h
  ⟨M, hM, dense5 𝒦 π x h M hM hE⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
