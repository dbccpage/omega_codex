import Mathlib

namespace PadicSections
namespace G

noncomputable def zmodMulPrime (l c : ℕ) : ZMod (l ^ c) →+ ZMod (l ^ (c + 1)) :=
  ZMod.lift (l ^ c) ⟨(AddMonoidHom.mulLeft (l : ZMod (l ^ (c + 1)))).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.coe_mulLeft, Int.cast_natCast]
    rw [← Nat.cast_mul, ← pow_succ']
    exact ZMod.natCast_self _⟩

theorem zmodMulPrime_int (l c : ℕ) (k : ℤ) :
    zmodMulPrime l c (k : ZMod (l ^ c)) = ((l * k : ℤ) : ZMod (l ^ (c + 1))) := by
  unfold zmodMulPrime
  rw [ZMod.lift_coe]
  simp

theorem zmodMulPrime_inj {l : ℕ} (hl : l.Prime) (c : ℕ) :
    Function.Injective (zmodMulPrime l c) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  rw [zmodMulPrime_int, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  push_cast at hy ⊢
  rw [pow_succ'] at hy
  exact (mul_dvd_mul_iff_left hl0).mp hy

theorem zmodMulPrime_range {l : ℕ} (c : ℕ) (h : l ∣ l ^ (c + 1)) (x : ZMod (l ^ (c + 1))) :
    ZMod.castHom h (ZMod l) x = 0 ↔ ∃ y, zmodMulPrime l c y = x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ZMod (l ^ c)), zmodMulPrime_int l c m⟩
  · rintro ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
    rw [zmodMulPrime_int, ZMod.intCast_eq_intCast_iff_dvd_sub] at hy
    have : (l : ℤ) ∣ k - l * m := (Dvd.dvd.trans (by push_cast; exact dvd_pow_self _ (by omega)) hy)
    have h2 : (l : ℤ) ∣ l * m := dvd_mul_right _ _
    have := dvd_add this h2
    simpa using this

end G
end PadicSections
