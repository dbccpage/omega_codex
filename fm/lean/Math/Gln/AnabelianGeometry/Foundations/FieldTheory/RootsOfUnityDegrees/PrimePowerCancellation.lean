import Mathlib

namespace PadicSections
namespace G

theorem castHom_eq_one_of_mul_primePow_unit_eq (l e k u : ℕ) (hl : l.Prime) (hu : ¬ l ∣ u)
    (y : ZMod (l ^ (k + e)))
    (hy : y * ((l ^ e * u : ℕ) : ZMod (l ^ (k + e))) = ((l ^ e * u : ℕ) : ZMod (l ^ (k + e)))) :
    ZMod.castHom (pow_dvd_pow l (Nat.le_add_right k e)) (ZMod (l ^ k)) y = 1 := by
  obtain ⟨A, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast]
  have h1 : (((A * ((l ^ e * u : ℕ) : ℤ) : ℤ)) : ZMod (l ^ (k + e))) =
      (((l ^ e * u : ℕ) : ℤ) : ZMod (l ^ (k + e))) := by
    push_cast at hy ⊢; exact hy
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 : ((l ^ k : ℕ) : ℤ) * ((l ^ e : ℕ) : ℤ) ∣ ((1 - A) * u) * ((l ^ e : ℕ) : ℤ) := by
    have : ((l ^ e * u : ℕ) : ℤ) - A * ((l ^ e * u : ℕ) : ℤ) = ((1 - A) * u) * ((l ^ e : ℕ) : ℤ) := by
      push_cast; ring
    rw [← this]
    have h3 : ((l ^ (k + e) : ℕ) : ℤ) = ((l ^ k : ℕ) : ℤ) * ((l ^ e : ℕ) : ℤ) := by
      push_cast; ring
    rw [← h3]; exact h1
  have hne : ((l ^ e : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_pos hl.pos e).ne'
  rw [mul_dvd_mul_iff_right hne] at h2
  have hcop : IsCoprime ((l ^ k : ℕ) : ℤ) (u : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hl).2 hu))
  have h4 := hcop.dvd_of_dvd_mul_right h2
  have h5 : ((A : ℤ) : ZMod (l ^ k)) = ((1 : ℤ) : ZMod (l ^ k)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact_mod_cast h4
  simpa using h5

end G
end PadicSections
