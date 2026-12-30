import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.CongruentEigenform
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.DimensionCount
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerCount
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.GaloisRepresentationProperties
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem formCount_of_isGround {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w) (ι : PadicAlgCl p ≃+* ℂ) : PCount C k w ι := by
  obtain ⟨Tw, g₁, hT, δ, hδ, hev⟩ := Count.countGood Count.lem2_holds Count.definiteUnitaryFormCount_holds hk hN hp hw ι
  refine ⟨Tw, hT.rank, hT.gap, δ, hδ, hev.mono ?_⟩
  intro e he
  refine ⟨he.1, he.2.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (he.1.subset fun _ h => h.1)))⟩
  rintro t ⟨ht, f, hf⟩
  obtain ⟨r, hr⟩ := Count.linked_of_good hk hN hp hw ι Tw g₁ e t f hf
  exact ⟨ht, f, hf.mem, r, hr⟩

end ArtinAllFieldsProofs.EligibleFormCount
