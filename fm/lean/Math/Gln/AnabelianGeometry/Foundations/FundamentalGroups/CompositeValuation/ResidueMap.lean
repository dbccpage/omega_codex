import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {L : Type} [Field L] (w : ValuationSubring L)

open Classical in
def residueOrZero (y : L) : IsLocalRing.ResidueField w :=
  if h : y ∈ w then IsLocalRing.residue w ⟨y, h⟩ else 0

theorem residueOrZero_of {y : L} (h : y ∈ w) : residueOrZero w y = IsLocalRing.residue w ⟨y, h⟩ := by
  simp [residueOrZero, h]

theorem residueOrZero_mul₂ {y z : L} (hy : y ∈ w) (hz : z ∈ w) :
    residueOrZero w (y * z) = residueOrZero w y * residueOrZero w z := by
  rw [residueOrZero_of w hy, residueOrZero_of w hz, residueOrZero_of w (mul_mem hy hz), ← map_mul]; rfl

theorem residueOrZero_one₂ : residueOrZero w 1 = 1 := by
  rw [residueOrZero_of w (one_mem w), ← map_one (IsLocalRing.residue w)]; rfl

theorem residueOrZero_pow {y : L} (hy : y ∈ w) (k : ℕ) : residueOrZero w (y ^ k) = residueOrZero w y ^ k := by
  induction k with
  | zero => simp [residueOrZero_one₂]
  | succ k ih => rw [pow_succ, residueOrZero_mul₂ w (pow_mem hy k) hy, ih, pow_succ]

theorem mem_of_valuation_eq_one {y : L} (h : w.valuation y = 1) : y ∈ w :=
  (ValuationSubring.valuation_le_one_iff w y).1 h.le

theorem valuation_inv_eq_one {y : L} (h : w.valuation y = 1) : w.valuation y⁻¹ = 1 := by
  rw [map_inv₀, h, inv_one]

theorem residueOrZero_inv {y : L} (h : w.valuation y = 1) :
    residueOrZero w y⁻¹ = (residueOrZero w y)⁻¹ := by
  have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have h1 := residueOrZero_mul₂ w (mem_of_valuation_eq_one w h) (mem_of_valuation_eq_one w (valuation_inv_eq_one w h))
  rw [mul_inv_cancel₀ hy0, residueOrZero_one₂] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem residueOrZero_eq_iff {y z : L} (hy : y ∈ w) (hz : z ∈ w) :
    residueOrZero w y = residueOrZero w z ↔ w.valuation (y - z) < 1 := by
  rw [residueOrZero_of w hy, residueOrZero_of w hz, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem residueOrZero_ne_zero {y : L} (h : w.valuation y = 1) : residueOrZero w y ≠ 0 := by
  intro h0
  have := residueOrZero_inv w h
  have h2 := residueOrZero_mul₂ w (mem_of_valuation_eq_one w h) (mem_of_valuation_eq_one w (valuation_inv_eq_one w h))
  have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  rw [mul_inv_cancel₀ hy0, residueOrZero_one₂, h0, zero_mul] at h2
  exact zero_ne_one h2.symm

theorem valuation_ringEquiv_lt_one_iff₃ (τ : L ≃+* L) (hτ : ∀ y, τ y ∈ w ↔ y ∈ w) {y : L} :
    w.valuation (τ y) < 1 ↔ w.valuation y < 1 := by
  have key : ∀ z : L, w.valuation z < 1 ↔ z ∈ w ∧ (z ≠ 0 → z⁻¹ ∉ w) := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
    have h0 : 0 < w.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
    rw [inv_le_one₀ h0]
    constructor
    · intro h; exact ⟨h.le, fun _ h' => absurd h (not_lt.2 h')⟩
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (fun he => h2 hz he.ge)
  rw [key, key, hτ]
  by_cases hy : y = 0
  · simp [hy]
  have hty : τ y ≠ 0 := by simpa using hy
  rw [← map_inv₀, hτ]
  tauto

theorem valuation_ringEquiv_eq_one_iff (τ : L ≃+* L) (hτ : ∀ y, τ y ∈ w ↔ y ∈ w) {y : L} :
    w.valuation (τ y) = 1 ↔ w.valuation y = 1 := by
  have hle : ∀ z, w.valuation (τ z) ≤ 1 ↔ w.valuation z ≤ 1 := fun z => by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hτ]
  constructor
  · intro h
    refine le_antisymm ((hle y).1 h.le) (not_lt.1 fun h' => ?_)
    rw [← valuation_ringEquiv_lt_one_iff₃ w τ hτ] at h'; exact ne_of_lt h' h
  · intro h
    refine le_antisymm ((hle y).2 h.le) (not_lt.1 fun h' => ?_)
    rw [valuation_ringEquiv_lt_one_iff₃ w τ hτ] at h'; exact ne_of_lt h' h

theorem residueOrZero_map (τ : L ≃+* L) (hτ : ∀ y, τ y ∈ w ↔ y ∈ w) {y z : L} (hy : y ∈ w) (hz : z ∈ w)
    (h : residueOrZero w y = residueOrZero w z) : residueOrZero w (τ y) = residueOrZero w (τ z) := by
  rw [residueOrZero_eq_iff w hy hz] at h
  rw [residueOrZero_eq_iff w ((hτ y).2 hy) ((hτ z).2 hz), ← map_sub, valuation_ringEquiv_lt_one_iff₃ w τ hτ]
  exact h

end HR
end G
end PadicSections
