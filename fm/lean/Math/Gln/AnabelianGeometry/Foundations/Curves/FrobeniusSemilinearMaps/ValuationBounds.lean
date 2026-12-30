import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponents

noncomputable section

namespace PadicSections
namespace G
namespace DiscretePlaceValuationBounds

open InverseFrobeniusLinearOrders

variable {F : Type} [Field F] (v : ValuationSubring F)

theorem orderAtLeast_iff_valuation_le {t : F} (ht : OrdOne v t) (x : F) (m : ℤ) :
    OrderAtLeast₃ v x m ↔ v.valuation x ≤ v.valuation t ^ m := by
  constructor
  · intro h; exact h t ht
  · intro h t' ht'; rw [KappaUniquenessOrders.unif_eq v ht ht']; exact h

theorem valuation_le_valuation_sum_of_distinct {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → F)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → v.valuation (f i) ≠ 0 → v.valuation (f i) ≠ v.valuation (f i')) :
    ∀ i ∈ s, v.valuation (f i) ≤ v.valuation (∑ k ∈ s, f k) := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (fun k => v.valuation (f k)) ⟨i, hi⟩
  by_cases h0 : v.valuation (f k) = 0
  · have := hmax i hi; rw [h0] at this; exact this.trans zero_le
  · have heq : v.valuation (∑ k ∈ s, f k) = v.valuation (f k) := by
      apply Valuation.map_sum_eq_of_lt _ hk
      intro i' hi'
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi'
      exact lt_of_le_of_ne (hmax i' hi'.1) (hd k hk i' hi'.1 (Ne.symm hi'.2) h0).symm
    rw [heq]; exact hmax i hi

variable {t : F} (ht : OrdOne v t) (h0 : v.valuation t ≠ 0)
include ht h0

theorem valuation_zpow_le_zpow_iff (a b : ℤ) : v.valuation t ^ a ≤ v.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) ht.1

theorem valuation_zpow_injective₂ {a b : ℤ} (h : v.valuation t ^ a = v.valuation t ^ b) : a = b :=
  le_antisymm ((valuation_zpow_le_zpow_iff v ht h0 b a).1 h.ge) ((valuation_zpow_le_zpow_iff v ht h0 a b).1 h.le)

theorem conv {p : ℕ} (c : F) (k j m : ℤ) (hdisc : ∀ x : F, x ≠ 0 → ∃ e : ℤ, v.valuation x = v.valuation t ^ e)
    (h : v.valuation c ^ p * v.valuation t ^ k ≤ v.valuation t ^ j)
    (hm : ∀ e : ℤ, j ≤ p * e + k → m ≤ e) : v.valuation c ≤ v.valuation t ^ m := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact zero_le
  obtain ⟨e, he⟩ := hdisc c hc
  rw [he, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0, valuation_zpow_le_zpow_iff v ht h0] at h
  rw [he, valuation_zpow_le_zpow_iff v ht h0]
  exact hm e (by linarith [mul_comm e (p : ℤ)])

end DiscretePlaceValuationBounds
end G
end PadicSections
