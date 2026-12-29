import WitnessedDifference.CountingCost

/-!
# Reducible Bookkeeping and Finite Counting Symmetry Obstruction (Slice S6)

Lean 4.33.0 core formalization (zero `placeholders`, zero `Classical.choice`) covering:
- `nonneg_pairs_self_dual`: Nonnegative two-sector pairs form a self-dual cone under `pair2`.
- `nonneg_splits_with_zero_pairing`: Every nonnegative pair decomposes into single-sector components
  with zero cross-pairing (`pair2 (u.1, 0) (0, u.2) = 0`).
- `cost_preserving_is_signed_permutation`: Every integer linear map preserving the two-sector
  counting cost `iabs u.1 + iabs u.2` is one of the 8 signed coordinate permutations (`±I`, `±X`, etc.),
  blocking continuous reversible transformations on the two-sector counting cone.
-/

namespace WitnessedDifference.BookkeepingObstruction

open WitnessedDifference.CountingCost

def pair2 (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

def nn (u : Int × Int) : Prop := 0 ≤ u.1 ∧ 0 ≤ u.2

/-- Nonnegative two-sector pairs are self-dual under the canonical pairing `pair2`. -/
theorem nonneg_pairs_self_dual (u : Int × Int) :
    nn u ↔ ∀ v : Int × Int, nn v → 0 ≤ pair2 u v := by
  constructor
  · intro hu v hv
    unfold nn at hu hv
    unfold pair2
    have h1 : 0 ≤ u.1 * v.1 := Int.mul_nonneg hu.1 hv.1
    have h2 : 0 ≤ u.2 * v.2 := Int.mul_nonneg hu.2 hv.2
    omega
  · intro h
    have h0 : (0 : Int) ≤ 0 := by decide
    have h1 : (0 : Int) ≤ 1 := by decide
    have h10 := h (1, 0) ⟨h1, h0⟩
    have h01 := h (0, 1) ⟨h0, h1⟩
    unfold pair2 at h10 h01
    unfold nn
    constructor <;> omega

/-- Every nonnegative pair splits into single-sector components with zero cross-pairing. -/
theorem nonneg_splits_with_zero_pairing (u : Int × Int) (hu : nn u) :
    nn (u.1, 0) ∧ nn (0, u.2)
  ∧ (u.1, 0).1 + (0, u.2).1 = u.1 ∧ (u.1, 0).2 + (0, u.2).2 = u.2
  ∧ pair2 (u.1, 0) (0, u.2) = 0 := by
  have h0 : (0 : Int) ≤ 0 := by decide
  unfold nn at hu ⊢
  unfold pair2
  refine ⟨⟨hu.1, h0⟩, ⟨h0, hu.2⟩, by omega, by omega, by omega⟩

private theorem iabs_add_eq_one {a b : Int} (h : iabs a + iabs b = 1) :
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  unfold iabs at h
  if ha0 : a = 0 then
    refine Or.inr ⟨ha0, ?_⟩
    if hb1 : b = 1 then
      exact Or.inl hb1
    else
      refine Or.inr ?_
      split at h <;> split at h <;> omega
  else
    refine Or.inl ⟨?_, ?_⟩
    · if ha1 : a = 1 then
        exact Or.inl ha1
      else
        refine Or.inr ?_
        split at h <;> split at h <;> omega
    · split at h <;> split at h <;> omega

/-- Cost-preserving integer maps on two sectors only permute and flip signs (order-8 group). -/
theorem cost_preserving_is_signed_permutation
    (m00 m01 m10 m11 : Int)
    (h : ∀ u : Int × Int,
           iabs (m00 * u.1 + m01 * u.2) + iabs (m10 * u.1 + m11 * u.2)
         = iabs u.1 + iabs u.2) :
    ((m00 = 1 ∨ m00 = -1) ∧ m01 = 0 ∧ m10 = 0 ∧ (m11 = 1 ∨ m11 = -1))
  ∨ (m00 = 0 ∧ (m01 = 1 ∨ m01 = -1) ∧ (m10 = 1 ∨ m10 = -1) ∧ m11 = 0) := by
  have h10 := h (1, 0)
  have h01 := h (0, 1)
  have h11 := h (1, 1)
  have h1m := h (1, -1)
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at h10 h01 h11 h1m
  have hr10 : iabs 1 + iabs 0 = 1 := rfl
  have hr01 : iabs 0 + iabs 1 = 1 := rfl
  have hr11 : iabs 1 + iabs 1 = 2 := rfl
  have hr1m : iabs 1 + iabs (-1) = 2 := rfl
  rw [hr10] at h10
  rw [hr01] at h01
  rw [hr11] at h11
  rw [hr1m] at h1m
  have hc0 := iabs_add_eq_one h10
  have hc1 := iabs_add_eq_one h01
  rcases hc0 with ⟨hm00, hm10⟩ | ⟨hm00, hm10⟩ <;> rcases hc1 with ⟨hm01, hm11⟩ | ⟨hm01, hm11⟩
  · exfalso
    rcases hm00 with rfl | rfl <;> rcases hm01 with rfl | rfl <;> subst hm10 <;> subst hm11
    · revert h1m; decide
    · revert h11; decide
    · revert h11; decide
    · revert h1m; decide
  · exact Or.inl ⟨hm00, hm01, hm10, hm11⟩
  · exact Or.inr ⟨hm00, hm01, hm10, hm11⟩
  · exfalso
    rcases hm10 with rfl | rfl <;> rcases hm11 with rfl | rfl <;> subst hm00 <;> subst hm01
    · revert h1m; decide
    · revert h11; decide
    · revert h11; decide
    · revert h1m; decide

end WitnessedDifference.BookkeepingObstruction
