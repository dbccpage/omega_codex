import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.ExponentCompatibility

noncomputable section

namespace PadicSections
namespace G
namespace ExponentDifferenceCongruence

open HE

variable {K : Type} [Field K] {p : ℕ}

theorem rel_dvd [hp : Fact p.Prime] [CharP (Cl K) p] {si siz : Cl K → Cl K} {a j jz : ℕ}
    (ha : 0 < a) (hjz : jz < a)
    (hsi : ∀ x : Cl K, x ^ (p ^ a) = x → si x = x ^ (p ^ j))
    (hsz : ∀ x : Cl K, x ^ (p ^ a) = x → siz x = x ^ (p ^ jz))
    {ze : Cl K} (hze : IsPrimitiveRoot ze (p ^ a - 1)) {n n' : ℤ}
    (h : si (ze ^ n) = siz (ze ^ n')) :
    ((p ^ a - 1 : ℕ) : ℤ) ∣ n * (p : ℤ) ^ ((j + (a - jz)) % a) - n' := by
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.out.pos
  have h2 : 2 ≤ p ^ a := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.out.pos ha
  have hz0 : ze ≠ 0 := hze.ne_zero (by omega)
  have hf := FrobeniusExponentCompatibility.prim_fix hp.out.pos hze
  have fixz : ∀ m : ℤ, (ze ^ m) ^ (p ^ a) = ze ^ m := by
    intro m
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hf]
  have e1 : si (ze ^ n) = ze ^ (n * ((p ^ j : ℕ) : ℤ)) := by
    rw [hsi _ (fixz n), zpow_mul, zpow_natCast]
  have e2 : siz (ze ^ n') = ze ^ (n' * ((p ^ jz : ℕ) : ℤ)) := by
    rw [hsz _ (fixz n'), zpow_mul, zpow_natCast]
  rw [e1, e2] at h
  have hd : ((p ^ a - 1 : ℕ) : ℤ) ∣ n * ((p ^ j : ℕ) : ℤ) - n' * ((p ^ jz : ℕ) : ℤ) :=
    (hze.zpow_eq_one_iff_dvd _).1 (by rw [zpow_sub₀ hz0, h, div_self (zpow_ne_zero _ hz0)])
  set m := j + (a - jz) with hm
  have hmod : p ^ m ≡ p ^ (m % a) [MOD p ^ a - 1] := by
    have h3 : p ^ a ≡ 1 [MOD p ^ a - 1] := Nat.modEq_sub h1
    have h4 := (h3.pow (m / a)).mul_right (p ^ (m % a))
    rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h4
    exact h4
  have hkey := (Nat.modEq_iff_dvd.1 hmod)
  obtain ⟨c1, hc1⟩ := hd
  obtain ⟨c2, hc2⟩ := hkey
  have hN : ((p ^ a - 1 : ℕ) : ℤ) = (p : ℤ) ^ a - 1 := by push_cast [Nat.cast_sub h1]; ring
  have ha' : (p : ℤ) ^ a = (p : ℤ) ^ jz * (p : ℤ) ^ (a - jz) := by
    rw [← pow_add]; congr 1; omega
  push_cast at hc1 hc2
  refine ⟨c1 * (p : ℤ) ^ (a - jz) + n * c2 + n', ?_⟩
  linear_combination (p : ℤ) ^ (a - jz) * hc1 + n * hc2 - n' * hN - n' * ha'

theorem exponent_difference_mod_compat {a a' j j' jz jz' : ℕ} (ha : 0 < a) (hd : a ∣ a') (hjz : jz < a)
    (hjz' : jz' < a') (hj : j' % a = j) (hz : jz' % a = jz) (hjlt : j < a) :
    (j' + (a' - jz')) % a' % a = (j + (a - jz)) % a := by
  rw [Nat.mod_mod_of_dvd _ hd]
  have e1 : j' + (a' - jz') + jz' ≡ j + (a - jz) + jz [MOD a] := by
    have r1 : j' + (a' - jz') + jz' = j' + a' := by omega
    have r2 : j + (a - jz) + jz = j + a := by omega
    rw [r1, r2]
    have s1 : j' + a' ≡ j' [MOD a] := by
      obtain ⟨k, rfl⟩ := hd
      exact Nat.add_mul_mod_self_left j' a k
    have s2 : j + a ≡ j [MOD a] := by simp [Nat.ModEq]
    have s3 : j' ≡ j [MOD a] := by
      unfold Nat.ModEq; rw [hj, Nat.mod_eq_of_lt hjlt]
    exact s1.trans (s3.trans s2.symm)
  have e2 : jz' ≡ jz [MOD a] := by
    unfold Nat.ModEq; rw [hz, Nat.mod_eq_of_lt hjz]
  exact Nat.ModEq.add_right_cancel e2 e1

end ExponentDifferenceCongruence
end G
end PadicSections
