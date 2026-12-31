import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Main
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}

theorem count (hk : IsGround C k) (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) (ι) : Count C k w ι := ArtinAllFieldsProofs.EligibleFormCount.count_top hk hN hp hw ι

end ArtinAllFields.EF.EveryFieldAutomorphy
