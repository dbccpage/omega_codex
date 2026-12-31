import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PlaceConventions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Reciprocity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.ResidualTriviality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Determinant
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.HodgeTateWeights
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.SevenPlacesCrystalline
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.SevenPlacesHodgeTate
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.SevenPlacesBreaks
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.WeilDeligneSupercuspidal
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PotentiallyCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem linked_of_good {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (_hN : p - 1 ∣ 2 * C.b) (_hp : p < C.N) (_hw : 2 * (p ^ 2 - 1) ∣ w) (ι : PadicAlgCl p ≃+* ℂ) :
    LinkedOfGoodP C k w ι := by
  intro Tw g₁ e t f hG
  have hrank : f.n = C.N := hG.mem.1.1.trans hG.tw.rank
  obtain ⟨r, hbel, hunr⟩ := galoisRepExistsUnramified_holds C k w ι Tw g₁ e t f hk hG hrank
  refine ⟨r, hG.mem.1.2.2, hrank, hbel, reductionTrivialCyclotomic_holds C k w ι Tw g₁ e t f hk hG hrank r hbel,
    detIsProP_holds C k w ι Tw g₁ e t f hk hG hrank r hbel, hunr, ?_, ?_⟩
  · intro g hg hs
    obtain ⟨v, a, hv, hvS, hsat, hcr, rW, hwd, hch⟩ :=
      seven_crys embeddingInducesPrime_holds C k w ι Tw g₁ e t f hk hG hrank r hbel g hg hs
    have hht := seven_ht embeddingInducesPrime_holds hodgeTateOfPolarised_holds C k w ι Tw g₁ e t f hk hG hrank r hbel g hg hs
    exact ⟨hcr, hht, fun i hi hi' =>
      seven_break C k w ι Tw g₁ e t f g v a _ rW hk hG hg hs hv hvS hsat hcr hht hwd hch i hi hi'⟩
  · exact ⟨g₁, hG.tw.v1.1, hG.tw.v1.2,
      v1_crys embeddingInducesPrime_holds hodgeTateOfPolarised_holds C k w ι Tw g₁ e t f hk hG hrank r hbel,
      v1_wd embeddingInducesPrime_holds C k w ι Tw g₁ e t f hk hG hrank r hbel⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
