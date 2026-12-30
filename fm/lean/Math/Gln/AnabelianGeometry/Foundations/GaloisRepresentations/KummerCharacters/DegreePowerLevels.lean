import Mathlib

namespace PadicSections
namespace G

theorem pow_eq_one_of_pow_eq_one_of_dvd {M : Type} [Monoid M] {y : M} {X Y : ℕ} (h : y ^ X = 1) (hXY : X ∣ Y) :
    y ^ Y = 1 := by
  obtain ⟨k, rfl⟩ := hXY
  rw [pow_mul, h, one_pow]

theorem torsion_pow_div_pow_pow_eq_one {M : Type} [Monoid M] {y : M} {l c A : ℕ} (h : y ^ A = 1) (hc : l ^ c ∣ A) :
    (y ^ (A / l ^ c)) ^ (l ^ c) = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hc, h]

theorem pow_div_pow_succ_pow_eq {M : Type} [Monoid M] {l c A A' : ℕ} (hl : 0 < l) {y y' : M}
    (hAA : A ∣ A') (hc : l ^ c ∣ A) (hc' : l ^ (c + 1) ∣ A') (hlev : y' ^ (A' / A) = y) :
    (y' ^ (A' / l ^ (c + 1))) ^ l = y ^ (A / l ^ c) := by
  obtain ⟨e, rfl⟩ := hAA
  obtain ⟨r, rfl⟩ := hc
  obtain ⟨s, hs⟩ := hc'
  have hlc : 0 < l ^ c := pow_pos hl c
  rw [← hlev, ← pow_mul, ← pow_mul]
  congr 1
  have h3 : l ^ c * r * e / l ^ (c + 1) = s := by
    rw [hs]; exact Nat.mul_div_cancel_left s (pow_pos hl _)
  have h2 : l ^ c * r / l ^ c = r := Nat.mul_div_cancel_left r hlc
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp at hs
    rcases hs with h | h
    · omega
    · subst h; simp
  · have h1 : l ^ c * r * e / (l ^ c * r) = e := Nat.mul_div_cancel_left e (Nat.mul_pos hlc hr)
    have h4 : s * l = e * r := by
      apply Nat.eq_of_mul_eq_mul_left hlc
      calc l ^ c * (s * l) = l ^ (c + 1) * s := by ring
        _ = l ^ c * r * e := hs.symm
        _ = l ^ c * (e * r) := by ring
    rw [h3, h1, h2, h4]

end G
end PadicSections
