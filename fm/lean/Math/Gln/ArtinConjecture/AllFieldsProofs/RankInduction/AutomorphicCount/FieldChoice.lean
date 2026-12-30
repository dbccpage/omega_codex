import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.KernelElementAndField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.NoBreak
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem crystallineField_of_isGround {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) : PLemma4 C k w := by
  intro V g hg hm hv hd
  obtain ⟨𝒦, hf, hT, hK, hc⟩ := l4a hk hp hw V g hg hm hv hd
  exact ⟨𝒦, hT, hK, l4b hk hp V g hg hm 𝒦 hf hT hc hv.wd⟩

end ArtinAllFieldsProofs.EligibleFormCount
