import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.BaseLine

namespace PadicSections
namespace G
namespace FrobeniusValuationPowers

open Classical

theorem vlt_iff {F : Type} [Field F] (u : ValuationSubring F) (x : F) :
    u.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ u := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : u.valuation x ≠ 0 := by simpa using hx
    constructor
    · intro h; exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
    · intro h; exact (one_lt_inv_iff₀.mp h).2

theorem keep_lt {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a, g a ∈ u ↔ a ∈ u) (x : HE.Cl K) : u.valuation (g x) < 1 ↔ u.valuation x < 1 := by
  rw [vlt_iff, vlt_iff, ← map_inv₀, hg]
  simp

theorem keep_pow {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a, g a ∈ u ↔ a ∈ u) (k : ℕ) : ∀ a, (g ^ k) a ∈ u ↔ a ∈ u := by
  induction k with
  | zero => intro a; simp
  | succ k ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hg]

theorem fr_pow {K : Type} [Field K] (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (n : ℕ)
    (h : HE.Fr p g u n) (k : ℕ) (hk : 1 ≤ k) : HE.Fr p (g ^ k) u (n * k) := by
  obtain ⟨hn, hg, hv⟩ := h
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), keep_pow g u hg k, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k with
  | zero => intro a ha; simpa using hv a ha
  | succ k ih =>
    intro a ha
    have hga : g a ∈ u := (hg a).mpr ha
    have e1 := ih (g a) hga
    have hq : (g ^ (k + 1 + 1)) a = (g ^ (k + 1)) (g a) := by
      rw [pow_succ, AlgEquiv.mul_apply]
    have hsplit : (g ^ (k + 1 + 1)) a - a ^ p ^ (n * (k + 1 + 1)) =
        ((g ^ (k + 1)) (g a) - (g a) ^ p ^ (n * (k + 1))) +
        ((g a) ^ p ^ (n * (k + 1)) - (a ^ p ^ n) ^ p ^ (n * (k + 1))) := by
      rw [hq, ← pow_mul, ← pow_add]
      ring_nf
    rw [hsplit]
    refine Valuation.map_add_lt _ e1 ?_
    have hd := sub_dvd_pow_sub_pow (⟨g a, hga⟩ : u) ⟨a ^ p ^ n, u.pow_mem ha _⟩ (p ^ (n * (k + 1)))
    obtain ⟨c, hc⟩ := hd
    have hc' : (g a) ^ p ^ (n * (k + 1)) - (a ^ p ^ n) ^ p ^ (n * (k + 1)) = (g a - a ^ p ^ n) * (c : HE.Cl K) := by
      have := congrArg (fun t : u => (t : HE.Cl K)) hc
      simpa using this
    rw [hc', map_mul]
    have hc1 : u.valuation (c : HE.Cl K) ≤ 1 := (u.valuation_le_one_iff _).mpr c.2
    calc u.valuation (g a - a ^ p ^ n) * u.valuation (c : HE.Cl K) ≤ u.valuation (g a - a ^ p ^ n) * 1 :=
          by gcongr
      _ = _ := mul_one _
      _ < 1 := hv a ha

end FrobeniusValuationPowers
end G
end PadicSections
