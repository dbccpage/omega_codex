import Mathlib

open Nat

namespace PadicSections
namespace G

noncomputable def PrimePartExponent (p n : ℕ) : ℕ :=
  if h : p.Prime ∧ n ≠ 0 then
    (Nat.chineseRemainder (Nat.Coprime.pow_left (n.factorization p)
      (Nat.coprime_ordCompl h.1 h.2)) 1 0).1
  else 0

theorem primePartExponent_modEq_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    PrimePartExponent p n ≡ 1 [MOD ordProj[p] n] := by
  unfold PrimePartExponent
  rw [dif_pos ⟨hp, hn⟩]
  exact (Nat.chineseRemainder _ 1 0).2.1

theorem ordCompl_dvd_primePartExponent {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ordCompl[p] n ∣ PrimePartExponent p n := by
  unfold PrimePartExponent
  rw [dif_pos ⟨hp, hn⟩]
  exact (Nat.modEq_zero_iff_dvd).mp (Nat.chineseRemainder _ 1 0).2.2

theorem primePartExponent_modEq_of_dvd {p n d : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : d ∣ n) :
    PrimePartExponent p n ≡ PrimePartExponent p d [MOD d] := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hd)
  have hco : Nat.Coprime (ordProj[p] d) (ordCompl[p] d) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hd0)
  have h1 : PrimePartExponent p n ≡ PrimePartExponent p d [MOD ordProj[p] d] :=
    (Nat.ModEq.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hn hd p) (primePartExponent_modEq_one hp hn)).trans
      (primePartExponent_modEq_one hp hd0).symm
  have h2 : PrimePartExponent p n ≡ PrimePartExponent p d [MOD ordCompl[p] d] :=
    ((Nat.modEq_zero_iff_dvd).mpr
      ((Nat.ordCompl_dvd_ordCompl_of_dvd hd p).trans (ordCompl_dvd_primePartExponent hp hn))).trans
      ((Nat.modEq_zero_iff_dvd).mpr (ordCompl_dvd_primePartExponent hp hd0)).symm
  have := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

theorem primePartExponent_modEq_one₂ {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hk : p ^ k ∣ n) :
    PrimePartExponent p n ≡ 1 [MOD p ^ k] :=
  Nat.ModEq.of_dvd (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn).mp hk))
    (primePartExponent_modEq_one hp hn)

end G
end PadicSections
