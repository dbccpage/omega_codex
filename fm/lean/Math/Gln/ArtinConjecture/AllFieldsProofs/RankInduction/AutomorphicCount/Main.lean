import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.FieldChoice
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Eligibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem count_top {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) (ι : PadicAlgCl p ≃+* ℂ) : Count C k w ι :=
  count_of_parts ι (formCount_of_isGround hk hN hp hw ι) (eligibleTwist_of_isGround hk hN hp hw ι) (crystallineField_of_isGround hk hp hw)

end ArtinAllFieldsProofs.EligibleFormCount
