import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Traces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives

theorem curveOfLayers_of (density : Step.Density) (chebotarev : Step.Chebotarev)
    (rational : RationalCombination) (cohomology : CohomologyTrace) (criterion : ProPGrothendieck.MonodromyTensorLemmas.EulerProductWidestForm) :
    Step.CurveOfLayers := by
  intro K _ _ X hX hA hD
  obtain ⟨g, n, hgn, h⟩ := hX.type
  obtain ⟨a, b, c, hp, hI⟩ := h.exists_presentation
  refine (hX.nonempty_model_iff Nat.prime_three).2 ((criterion.2 3 K _ X.Δ X.E X.inertiaSets
    X.Δ.subtype X.proj (by decide) X.exact hX.conj_mem_inertiaSets g n a b c hgn hp hI).2 ?_)
  refine Nat.infinite_setOfPred_prime.mono fun ℓ hℓ => ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact ⟨this, correspondenceTraces density chebotarev rational cohomology hX (hA ℓ) hD⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
