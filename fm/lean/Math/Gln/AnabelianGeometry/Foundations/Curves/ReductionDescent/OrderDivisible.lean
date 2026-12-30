import Mathlib

namespace PadicSections
namespace G

theorem dvd_of_valuation_pow_eq_uniformizer_zpow₂ {F' : Type} [Field F'] (W : ValuationSubring F') (t y : F')
    (ht : W.valuation t < 1) (hmax : ∀ a : F', W.valuation a < 1 → W.valuation a ≤ W.valuation t)
    (ht0 : t ≠ 0) (l : ℕ) (hl : 0 < l) (m : ℤ) (h : W.valuation y ^ l = W.valuation t ^ m) :
    (l : ℤ) ∣ m := by
  set g := W.valuation t with hg
  have hg0 : g ≠ 0 := (map_ne_zero _).2 ht0
  have hlz : (0 : ℤ) < l := by exact_mod_cast hl
  set q := m / (l : ℤ)
  set r := m % (l : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hlz.ne'
  have hrl : r < l := Int.emod_lt_of_pos _ hlz
  have hmr : m = l * q + r := by have := Int.emod_add_mul_ediv m (l : ℤ); simp only [q, r]; linarith
  let z := y * t ^ (-q)
  have hz : W.valuation z ^ l = g ^ r := by
    simp only [z, map_mul, map_zpow₀, mul_pow, h, ← hg]
    rw [← zpow_natCast (g ^ (-q)) l, ← zpow_mul, ← zpow_add₀ hg0]
    congr 1
    rw [hmr]; ring
  by_contra hdvd
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h' | h'
    · exact h'
    · exact absurd ⟨q, by rw [hmr, ← h']; ring⟩ hdvd
  obtain ⟨rn, hrn⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg hr0).symm⟩
  rw [hrn, zpow_natCast] at hz
  have hrn1 : 0 < rn := by omega
  have hrnl : rn < l := by omega
  have hgr : g ^ rn < 1 := pow_lt_one₀ zero_le ht hrn1.ne'
  have hz1 : W.valuation z < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := l) hc
    rw [hz] at this
    exact absurd hgr (not_lt.2 this)
  have hzg := hmax z hz1
  have h1 : g ^ rn ≤ g ^ l := by rw [← hz]; exact pow_le_pow_left₀ zero_le hzg l
  have h2 : g ^ l < g ^ rn := pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hg0) ht hrnl
  exact absurd h1 (not_le.2 h2)

end G
end PadicSections
