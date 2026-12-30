import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits

noncomputable section

namespace PadicSections
namespace G
namespace TowerInclusionValuation

open B FrattiniFrame TowerRestriction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S₀ S₁ : Set (HPlace k L)}

def inc (h : twT k L A l S₀ ≤ twT k L A l S₁) : twT k L A l S₀ →+* twT k L A l S₁ :=
  (IntermediateField.inclusion h).toRingHom

theorem inc_alg (h : twT k L A l S₀ ≤ twT k L A l S₁) (t : L) :
    inc h (algebraMap L _ t) = algebraMap L _ t := by
  unfold inc
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem inc_val (h : twT k L A l S₀ ≤ twT k L A l S₁) (y : twT k L A l S₀) :
    ((inc h y : twT k L A l S₁) : A) = (y : A) := by
  unfold inc
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_inclusion]

theorem comap_eq (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) : W₀.1 = W₁.1.comap (inc h) := by
  ext y
  rw [ValuationSubring.mem_comap]
  exact (hA y (inc h y) (inc_val h y)).symm

theorem lt_iff (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) (a : twT k L A l S₀) :
    W₀.1.valuation a < 1 ↔ W₁.1.valuation (inc h a) < 1 := by
  rw [comap_eq h W₁ W₀ hA]; exact comap_valuation_lt_one_iff₁₆ _ _ a

theorem valuation_eq_zpow_iff_inclusion (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) (a c : twT k L A l S₀) (j : ℤ) :
    W₀.1.valuation a = W₀.1.valuation c ^ j ↔
      W₁.1.valuation (inc h a) = W₁.1.valuation (inc h c) ^ j := by
  rw [comap_eq h W₁ W₀ hA]; exact valuation_comap_eq_zpow_iff _ _ a c j

theorem one_iff (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) (a : twT k L A l S₀) :
    W₀.1.valuation a = 1 ↔ W₁.1.valuation (inc h a) = 1 := by
  have := valuation_eq_zpow_iff_inclusion h W₁ W₀ hA a 1 0
  simpa using this

theorem below_eq (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) :
    W₁.1.comap (algebraMap L _) = W₀.1.comap (algebraMap L _) := by
  rw [comap_eq h W₁ W₀ hA, ValuationSubring.comap_comap]
  congr 1

theorem down (h : twT k L A l S₀ ≤ twT k L A l S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) (hA : Above k L A l W₁ W₀) {b : ℕ} {ze : k}
    (si : towerGaloisGroup₂ k L A l S₁) (ta : towerGaloisGroup₂ k L A l S₀) (hst : ∀ y, inc h (ta y) = si (inc h y))
    (hc : IsCanonicalGeneratorAtLevel l b ze W₁ si) : IsCanonicalGeneratorAtLevel l b ze W₀ ta := by
  have hW := comap_eq h W₁ W₀ hA
  unfold IsCanonicalGeneratorAtLevel at hc ⊢
  obtain ⟨hc1, hc2⟩ := hc
  have hs : ∀ a, si a ∈ W₁.1 ↔ a ∈ W₁.1 := hc1
  refine ⟨?_, fun V hV t ht m y hy hv => ?_⟩
  · show ∀ a, ta a ∈ W₀.1 ↔ a ∈ W₀.1
    intro a
    rw [hW, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hst]
    exact hs (inc h a)
  · have hV1 : W₁.1.comap (algebraMap L _) = V.1 := (below_eq h W₁ W₀ hA).trans hV
    have hy1 : inc h y ≠ 0 := fun h0 => hy ((inc h).injective (h0.trans (map_zero _).symm))
    have hv1 := (one_iff h W₁ W₀ hA _).1 hv
    rw [map_mul, map_pow, map_zpow₀, inc_alg] at hv1
    have := hc2 V hV1 t ht m (inc h y) hy1 hv1
    rw [lt_iff h W₁ W₀ hA, map_sub, map_div₀, map_zpow₀, inc_alg, hst]
    exact this

end TowerInclusionValuation
end G
end PadicSections
