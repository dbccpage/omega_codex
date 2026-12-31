import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.PeriodicElementValuation
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

section LocA

variable {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem resLocA_orbit [Algebra.IsAlgebraic K Om] (τ : Om ≃ₐ[K] Om) (a : Om) :
    ∃ n : ℕ, 1 ≤ n ∧ (τ ^ n) a = a := by
  classical
  set P := minpoly K a
  have hP : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hfin : (P.rootSet Om).Finite := Polynomial.rootSet_finite P Om
  have hmem : ∀ k : ℕ, (τ ^ k) a ∈ P.rootSet Om := by
    intro k
    rw [Polynomial.mem_rootSet_of_ne hP]
    have : aeval ((τ ^ k) a) P = (τ ^ k) (aeval a P) :=
      (Polynomial.aeval_algHom_apply ((τ ^ k).toAlgHom) a P)
    rw [this, minpoly.aeval, map_zero]
  have : Finite (P.rootSet Om) := hfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(τ ^ k) a, hmem k⟩ : P.rootSet Om))
  have heq' : (τ ^ i) a = (τ ^ j) a := congrArg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have : (τ ^ i) ((τ ^ (j - i)) a) = (τ ^ i) a := by
      rw [← AlgEquiv.mul_apply, ← pow_add, show i + (j - i) = j by omega, heq']
    exact (τ ^ i).injective this
  · refine ⟨i - j, by omega, ?_⟩
    have : (τ ^ j) ((τ ^ (i - j)) a) = (τ ^ j) a := by
      rw [← AlgEquiv.mul_apply, ← pow_add, show j + (i - j) = i by omega, heq']
    exact (τ ^ j).injective this

theorem resLocA_val [Algebra.IsAlgebraic K Om] (w : ValuationSubring Om) (τ : Om ≃ₐ[K] Om)
    (hτ : ∀ a, τ a ∈ w ↔ a ∈ w) (a : Om) : w.valuation (τ a) = w.valuation a := by
  obtain ⟨n, hn, hna⟩ := resLocA_orbit τ a
  refine CRdSixC2SecResKumB2_valFix w τ.toRingEquiv hτ a n hn ?_
  have : (⇑τ.toRingEquiv) = ⇑τ := rfl
  rw [this, ← AlgEquiv.coe_pow]
  exact hna

theorem resLocA_val_one (w : ValuationSubring Om) {x : Om} {m : ℕ} (hm : m ≠ 0)
    (hx : x ^ m = 1) : w.valuation x = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm] at hx; exact zero_ne_one hx
  have h1 : x ∈ w := (valuationSubring_pow_mem_iff w hm x).1 (by rw [hx]; exact w.one_mem)
  have h2 : x⁻¹ ∈ w := (valuationSubring_pow_mem_iff w hm x⁻¹).1 (by rw [inv_pow, hx, inv_one]; exact w.one_mem)
  have a1 : w.valuation x ≤ 1 := (w.valuation_le_one_iff x).2 h1
  have a2 : w.valuation x⁻¹ ≤ 1 := (w.valuation_le_one_iff _).2 h2
  have hprod : w.valuation x * w.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  by_contra hne
  have hlt : w.valuation x < 1 := lt_of_le_of_ne a1 hne
  have : w.valuation x * w.valuation x⁻¹ < 1 := mul_lt_one_of_lt_of_le hlt a2
  rw [hprod] at this
  exact lt_irrefl _ this

end LocA

end LFunctionModPrime
end G
end PadicSections
