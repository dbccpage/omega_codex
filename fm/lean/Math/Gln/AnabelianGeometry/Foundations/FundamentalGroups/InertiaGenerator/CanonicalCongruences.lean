import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TameCharacterValues

namespace PadicSections
namespace G

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem valuation_sub_lt_one_of_div {a b ζ : T} (hζ : W.valuation ζ = 1) (hab : W.valuation (a / b - 1) < 1)
    (hb : W.valuation (b - ζ) < 1) : W.valuation (a - ζ) < 1 := by
  have hb1 := valuation_eq_one_of_sub_lt_one₂ W hζ hb
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hb1; exact zero_ne_one hb1
  have : a - ζ = (a / b - 1) * b + (b - ζ) := by field_simp; ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hb)
  rw [map_mul, hb1, mul_one]; exact hab

theorem valuation_mul_sub_mul_units_lt_one {a b ζ₁ ζ₂ : T} (h₁ : W.valuation ζ₁ = 1) (h₂ : W.valuation ζ₂ = 1)
    (ha : W.valuation (a - ζ₁) < 1) (hb : W.valuation (b - ζ₂) < 1) :
    W.valuation (a * b - ζ₁ * ζ₂) < 1 :=
  valuation_mul_sub_mul_lt_one₉ W (valuation_eq_one_of_sub_lt_one₂ W h₁ ha).le h₂.le ha hb

theorem canonical_congruences_of_uniformizer [Normal L K] (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    {π : T} (hπK : π ∈ K) (hπ0 : π ≠ 0) (hπ1 : W.valuation π < 1)
    (hval : ∀ y ∈ K, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) {l b : ℕ} {t : L}
    (hte : W.valuation (algebraMap L T t) = W.valuation π ^ (l ^ b)) (hl : 0 < l) {z : ℕ → k}
    (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W)
    (hσπ : W.valuation (σ π / π - algebraMap L T (algebraMap k L (z b))) < 1) :
    ∀ y ∈ K, ∀ (a : ℕ) (m : ℤ), y ≠ 0 →
      W.valuation (y ^ (l ^ a) * algebraMap L T t ^ (-m)) = 1 →
      W.valuation (σ y / y - algebraMap L T (algebraMap k L (z a)) ^ m) < 1 := by
  intro y hy a m hy0 hadm
  obtain ⟨j, hj⟩ := hval y hy hy0
  have hvπ0 : W.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have hexp : j * (l : ℤ) ^ a = (l : ℤ) ^ b * m := by
    rw [map_mul, map_pow, map_zpow₀, hj, hte, ← zpow_natCast (W.valuation π ^ j),
      ← zpow_natCast (W.valuation π) (l ^ b), ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hvπ0] at hadm
    have := (zpow_right_strictAnti₀ (zero_lt_iff.2 hvπ0) hπ1).injective
      (hadm.trans (zpow_zero _).symm)
    push_cast at this
    linarith
  have hroot : z b ^ j = z a ^ m := compatibleRoots_zpow_eq hl hz hexp
  have hζ1 : W.valuation (algebraMap L T (algebraMap k L (z b))) = 1 :=
    valuation_const_eq_one₅ ((algebraMap L T).comp (algebraMap k L)) W hk (compatibleRoots_ne_zero hl hz b)
  have hq := valuation_aut_div_uniformizer_quotient_zpow W K hk hres σ hσW hπK hπ0 hy hy0 hj
  have hr := valuation_zpow_sub_one_lt_one₂ W ((iff_div W hζ1).1 hσπ) j
  have hζj : W.valuation (algebraMap L T (algebraMap k L (z b)) ^ j) = 1 := by
    rw [map_zpow₀, hζ1, one_zpow]
  rw [div_zpow, ← iff_div W hζj] at hr
  have := valuation_sub_lt_one_of_div W hζj hq hr
  rwa [← map_zpow₀, ← map_zpow₀, hroot, map_zpow₀, map_zpow₀] at this

end

end G
end PadicSections
