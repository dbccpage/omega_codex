import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusQuotientInertia

theorem val_lt {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (g' : HE.GK K)
    (hg : ∀ a, g' a ∈ u ↔ a ∈ u) (x : HE.Cl K) (hx : x ∈ u) (h : u.valuation (g' x) < 1) :
    u.valuation x < 1 := by
  by_contra hc
  have h1 : u.valuation x = 1 := le_antisymm ((u.valuation_le_one_iff x).mpr hx) (not_lt.mp hc)
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  have h2 : x⁻¹ ∈ u := by rw [← u.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have h3 : g' x⁻¹ ∈ u := (hg _).mpr h2
  rw [map_inv₀] at h3
  have h4 := (u.valuation_le_one_iff _).mpr h3
  rw [map_inv₀] at h4
  have hne : u.valuation (g' x) ≠ 0 := by simp [hx0]
  have h5 : 1 ≤ u.valuation (g' x) := (inv_le_one₀ (zero_lt_iff.mpr hne)).mp h4
  exact absurd h (not_lt.mpr h5)

theorem inert (K : Type) [Field K] (u : ValuationSubring (HE.Cl K)) (g g' : HE.GK K)
    (hg : HE.FrobAt g u) (hg' : HE.FrobAt g' u) : HE.InertAt (g'⁻¹ * g) u := by
  have e1 : ∀ a, g' ((g'⁻¹ * g) a) = g a := by
    intro a; simp [AlgEquiv.mul_apply]
  have hm : ∀ a, (g'⁻¹ * g) a ∈ u ↔ a ∈ u := by
    intro a
    rw [← hg'.1, e1, hg.1]
  refine ⟨hm, fun a ha => ?_⟩
  apply val_lt u g' hg'.1 _ (sub_mem ((hm a).mpr ha) ha)
  rw [map_sub, e1]
  have : g a - g' a = (g a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below u))) -
      (g' a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below u))) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hg.2 a ha) (hg'.2 a ha))

end FrobeniusQuotientInertia

theorem frobeniusQuotientInertia_holds : Fr0InL := FrobeniusQuotientInertia.inert
end G
end PadicSections
