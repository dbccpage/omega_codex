import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.IntegralClosure
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData WithZero

variable {X : FrobeniusLevelData}

theorem exists_valuation_of_isMaximal (hX : X.IsFrobeniusLevelData) (m : Ideal (IntegralClosureAdjoin₂ X)) (hmx : m.IsMaximal) (hm : m ≠ ⊥) :
    ∃ w : Valuation X.K ℤᵐ⁰, ∃ t : X.K, w t = exp (-1) ∧
      (∀ o : IntegralClosureAdjoin₂ X, w (o : X.K) ≤ 1) ∧ (∀ o : IntegralClosureAdjoin₂ X, w (o : X.K) < 1 ↔ o ∈ m) ∧
      (∀ x : X.K, w x ≤ 1 → ∃ a s : IntegralClosureAdjoin₂ X, s ∉ m ∧ x = (a : X.K) / (s : X.K)) ∧
      ∃ V : ValuationSubring X.K, V ≠ ⊤ ∧ (∀ o : IntegralClosureAdjoin₂ X, (o : X.K) ∈ V) ∧
        (∀ x, V.valuation x < 1 ↔ w x < 1) ∧ (∀ x, V.valuation x = 1 ↔ w x = 1) := by
  have := isDedekindDomain_integralClosure_adjoin₂ hX
  have := isFractionRing_integralClosure_adjoin₂ hX
  let v : IsDedekindDomain.HeightOneSpectrum (IntegralClosureAdjoin₂ X) := ⟨m, hmx.isPrime, hm⟩
  set w := v.valuation X.K with hw
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer X.K
  have hle : ∀ o : IntegralClosureAdjoin₂ X, w (o : X.K) ≤ 1 := fun o => v.valuation_le_one o
  have hlt : ∀ o : IntegralClosureAdjoin₂ X, w (o : X.K) < 1 ↔ o ∈ m := fun o => v.valuation_lt_one_iff_mem o
  set V := w.valuationSubring with hV
  have heq : w.IsEquiv V.valuation := Valuation.isEquiv_valuation_valuationSubring w
  have hv : ∀ o : IntegralClosureAdjoin₂ X, (algebraMap (IntegralClosureAdjoin₂ X) X.K o) ∈ V := fun o =>
    (Valuation.mem_valuationSubring_iff w _).2 (hle o)
  have hP : ∀ o, o ∈ ValuationCentre (algebraMap (IntegralClosureAdjoin₂ X) X.K) V hv ↔ o ∈ m := by
    intro o
    rw [mem_valuationCentre_iff, ← heq.lt_one_iff_lt_one]
    exact hlt o
  have hf : Function.Injective (algebraMap (IntegralClosureAdjoin₂ X) X.K) := Subtype.val_injective
  have hfrac : ∀ x : X.K, ∃ b c : IntegralClosureAdjoin₂ X, c ≠ 0 ∧
      x = algebraMap (IntegralClosureAdjoin₂ X) X.K b / algebraMap (IntegralClosureAdjoin₂ X) X.K c := fun x => by
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := IntegralClosureAdjoin₂ X) x
    exact ⟨b, c, nonZeroDivisors.ne_zero hc, rfl⟩
  have hPne : ValuationCentre (algebraMap (IntegralClosureAdjoin₂ X) X.K) V hv ≠ ⊥ := by
    intro h
    apply hm
    ext o
    rw [← hP, h]
  refine ⟨w, t, ht, hle, hlt, fun x hx => ?_, V, ?_, hv, fun x => (heq.lt_one_iff_lt_one).symm,
    fun x => (heq.eq_one_iff_eq_one).symm⟩
  · obtain ⟨a, s, hs, he⟩ := exists_eq_div_notMem_valuationCentre (algebraMap (IntegralClosureAdjoin₂ X) X.K) hf hfrac V hv hPne x
      ((Valuation.mem_valuationSubring_iff w _).2 hx)
    exact ⟨a, s, fun h => hs ((hP s).2 h), he⟩
  · intro hVt
    have hmem : t⁻¹ ∈ V := by rw [hVt]; exact ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, ht, ← exp_neg, neg_neg, ← exp_zero,
      exp_le_exp] at hmem
    omega

end Hzk
end G
end PadicSections
