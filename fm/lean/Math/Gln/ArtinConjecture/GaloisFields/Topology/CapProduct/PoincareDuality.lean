import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapPoincareDualSign
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma chainIntegral_neg {n : ℕ} (β : X.ValuedDifferentialForm n) (z : X.SimplexChains n) : X.simplexChainIntegral β (-z) = -X.simplexChainIntegral β z := by
  simp only [Setup.simplexChainIntegral, Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, dotProduct_neg,
    integral_neg, Finset.sum_neg_distrib]

lemma cycle_neg (dual : Bool) {n : ℕ} {z : X.SimplexChains n} (h : X.Cycle dual z) : X.Cycle dual (-z) := by
  refine ⟨fun c hc => h.1 c (by simpa only [Finsupp.support_neg] using hc), fun F hn hF => ?_⟩
  have h2 := h.2 F hn hF
  simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, dotProduct_neg, mul_neg,
    Finset.sum_neg_distrib, neg_eq_zero] at h2 ⊢
  exact h2

end ArtinGaloisProofs.CapPoincareDualSign

theorem ArtinGalois.Z.capPoincareDualityOfCupCone_holds : ArtinGalois.Z.CapPoincareDualityOfCupCone := by
  unfold ArtinGalois.Z.CapPoincareDualityOfCupCone
  intro hcyc cupProductCompat K _ _ N X₀ o₀
  obtain ⟨ε, hε⟩ := cupProductCompat K N X₀ o₀
  refine ⟨ε, fun X o hm hfix ho D η c ch hD hη hstd hsh hfund => ?_⟩
  have hC := hcyc K N X o hm η c ch hη hstd hsh hfund
  have hP := hε X o hm hfix ho D η c ch hD hη hstd hsh hfund
  rcases Int.units_eq_one_or ε with h | h <;> subst h
  · refine ⟨by simpa using hC, fun β hβ => ?_⟩
    simpa using hP β hβ
  · refine ⟨by simpa using ArtinGaloisProofs.CapPoincareDualSign.cycle_neg X false hC, fun β hβ => ?_⟩
    simpa [ArtinGaloisProofs.CapPoincareDualSign.chainIntegral_neg] using hP β hβ
