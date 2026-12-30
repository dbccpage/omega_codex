import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.DifferenceUnit

noncomputable section

namespace PadicSections
namespace G
namespace PartialRingHom

variable {Om F : Type} [Field Om] [Field F]

def IsRingHomOn₂ (S : Subring Om) (φ : Om → F) : Prop :=
  φ 1 = 1 ∧ ∀ x ∈ S, ∀ y ∈ S, φ (x + y) = φ x + φ y ∧ φ (x * y) = φ x * φ y

variable {S : Subring Om} {φ : Om → F}

theorem map_zero (h : IsRingHomOn₂ S φ) : φ 0 = 0 := by
  have := (h.2 0 S.zero_mem 0 S.zero_mem).1
  rw [add_zero] at this
  linear_combination -this

theorem map_sub (h : IsRingHomOn₂ S φ) {x y : Om} (hx : x ∈ S) (hy : y ∈ S) : φ (x - y) = φ x - φ y := by
  have := (h.2 (x - y) (S.sub_mem hx hy) y hy).1
  rw [sub_add_cancel] at this
  linear_combination -this

theorem map_mul (h : IsRingHomOn₂ S φ) {x y : Om} (hx : x ∈ S) (hy : y ∈ S) : φ (x * y) = φ x * φ y :=
  (h.2 x hx y hy).2

theorem map_natCast (h : IsRingHomOn₂ S φ) (n : ℕ) : φ (n : Om) = (n : F) := by
  induction n with
  | zero => simpa using map_zero h
  | succ n ih =>
    push_cast
    rw [(h.2 _ (natCast_mem S n) 1 S.one_mem).1, ih, h.1]

theorem map_pow (h : IsRingHomOn₂ S φ) {x : Om} (hx : x ∈ S) (k : ℕ) : φ (x ^ k) = φ x ^ k := by
  induction k with
  | zero => simpa using h.1
  | succ k ih => rw [pow_succ, map_mul h (S.pow_mem hx k) hx, ih, pow_succ]

theorem inj (p : ℕ) (hp : p.Prime) [CharP F p] (h : IsRingHomOn₂ S φ) {x y : Om} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hy : ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y)
    (he : φ x = φ y) : x = y := by
  by_contra hxy
  obtain ⟨n, hn, hxn, hyn⟩ := FiniteConstantPowers.common hx hy
  have hq : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  obtain ⟨w, hw, hxw⟩ := FiniteConstantPowers.key S hq hxS hyS hxn hyn hxy
  have h1 := congrArg φ hxw
  rw [map_mul h (S.sub_mem hxS hyS) hw, map_sub h hxS hyS, he, sub_self, zero_mul,
    map_sub h (natCast_mem S _) S.one_mem, map_natCast h, h.1] at h1
  have h2 : ((p ^ n : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  rw [h2] at h1
  simp at h1

end PartialRingHom
end G
end PadicSections
