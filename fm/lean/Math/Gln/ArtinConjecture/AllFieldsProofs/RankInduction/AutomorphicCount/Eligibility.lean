import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.TwistCharacter
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.TwistInvariance
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.OrdinaryFlag
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.ResiduallyTrivialBasis
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Purity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.WeakBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem eligibleTwist_of_isGround {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) (ι : PadicAlgCl p ≃+* ℂ) : EligibleTwistExists C k w ι := by
  intro Tw e t f r hM hL
  obtain ⟨χ, hχ⟩ := e1a hk hN hp hw ι f r hL
  have h₁ := e1b hk hp ι f r χ hL hχ
  obtain ⟨r₂, h₂, hres, hirr⟩ := e3 hk hp r (twist r χ) h₁
  refine ⟨r₂, ⟨h₂.rep, h₂.unr, h₂.dual, hres, hirr, fun g hg hs => ?_, h₂.v1⟩, e4a hk ι Tw e t f r r₂ hM hL h₂,
    fun K _ h hK => e4b hk ι Tw e t f r r₂ hM hL h₂ K h hK⟩
  obtain ⟨hc, hH, hb⟩ := h₂.ord g hg hs
  exact e2 hk hp g hg hs _ hc hH hb

end ArtinAllFieldsProofs.EligibleFormCount
