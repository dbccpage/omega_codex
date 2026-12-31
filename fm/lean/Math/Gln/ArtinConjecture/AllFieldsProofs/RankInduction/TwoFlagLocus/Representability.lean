import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.RepresentabilityStatement
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ClosedCharts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.C
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

theorem wRep_holds : WRepHead O D k := by
  intro 𝔶 S _ b b₀ _ _
  have := isCNL_quotient_locusIdeal (O := O) k S
  refine ⟨isNoetherianRing_of_surjective _ _ (Ideal.Quotient.factor (le_sup_left : wCore O k S ≤ wAll O k S b₀))
    (Ideal.Quotient.factor_surjective _), fun B _ _ _ ψ _ h => ?_⟩
  exact ((wProblem k S).le_ker ψ).1 (by rwa [← wCore_eq])

end ArtinAllFieldsProofs.TwoFlagLocus.C
