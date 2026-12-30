import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.FiniteFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem adjoin_coe_mem_of_valuation_aeval_eq_one {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    (v : ValuationSubring M) (x : M) (hx : x ∈ v) (htr : Transcendental k x)
    (hunit : ∀ g : k[X], g ≠ 0 → v.valuation (aeval x g) = 1)
    (f : IntermediateField.adjoin k {x}) : (f : M) ∈ v := by
  obtain ⟨r, rfl⟩ := (RatFunc.algEquivOfTranscendental x htr).surjective f
  rw [RatFunc.algEquivOfTranscendental_apply, div_eq_mul_inv]
  have hd := hunit _ (RatFunc.denom_ne_zero r)
  have hd0 : aeval x (RatFunc.denom r) ≠ 0 := aeval_ne_zero_of_transcendental₂ x htr _ (RatFunc.denom_ne_zero r)
  refine v.mul_mem _ _ (aeval_mem_valuationSubring_of_finite v x hx _) ?_
  exact ((valuation_eq_one_iff_mem_and_inv_mem₂₀ v _ hd0).1 hd).2

theorem mem_of_isAlgebraic_of_forall_coe_mem {k M : Type} [Field k] [Field M] [Algebra k M]
    (v : ValuationSubring M) (L : IntermediateField k M) (hL : ∀ f : L, (f : M) ∈ v)
    [Algebra.IsAlgebraic L M] (a : M) : a ∈ v := by
  obtain ⟨f, hm, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := L) a).isIntegral
  let φ : L →+* v := (algebraMap L M).codRestrict v hL
  have hint : IsIntegral v a := by
    refine ⟨f.map φ, hm.map φ, ?_⟩
    rw [eval₂_map]
    exact hf
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v) (K := M)).1 hint
  rw [← hy]
  exact y.2

theorem residueAlgebraicOverConstants_holds : ResidueAlgebraicOverConstants := by
  intro k M _ _ _ hk hF v hv x hx
  have := hk
  by_cases halg : IsAlgebraic k x
  · obtain ⟨g, hg0, hg⟩ := halg
    exact ⟨g, hg0, by rw [hg, map_zero]; exact zero_lt_one⟩
  · by_contra H
    push Not at H
    have hunit : ∀ g : k[X], g ≠ 0 → v.valuation (aeval x g) = 1 := fun g hg =>
      le_antisymm ((v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_finite v x hx g)) (H g hg)
    have := isAlgebraic_adjoin_of_isFunField hF x halg
    apply hv
    rw [eq_top_iff]
    intro a _
    exact mem_of_isAlgebraic_of_forall_coe_mem v _ (adjoin_coe_mem_of_valuation_aeval_eq_one v x hx halg hunit) a

end KummerReductionSourceData
end G
end PadicSections
