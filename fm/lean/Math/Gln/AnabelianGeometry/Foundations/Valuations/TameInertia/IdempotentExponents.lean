import Mathlib

namespace PadicSections
namespace G

theorem coprime_pow_ordCompl_factorial {r : ℕ} (hr : r.Prime) (n : ℕ) :
    Nat.Coprime (r ^ n) (ordCompl[r] n.factorial) :=
  (Nat.coprime_ordCompl hr (Nat.factorial_ne_zero n)).pow_left n

def ProPartExponent {r : ℕ} (hr : r.Prime) (n : ℕ) : ℕ :=
  (Nat.chineseRemainder (coprime_pow_ordCompl_factorial hr n) 1 0).1

theorem proPartExponent_one {r : ℕ} (hr : r.Prime) (n : ℕ) : ProPartExponent hr n ≡ 1 [MOD r ^ n] :=
  (Nat.chineseRemainder (coprime_pow_ordCompl_factorial hr n) 1 0).2.1

theorem proPartExponent_zero {r : ℕ} (hr : r.Prime) (n : ℕ) :
    ordCompl[r] n.factorial ∣ ProPartExponent hr n :=
  (Nat.modEq_zero_iff_dvd).mp (Nat.chineseRemainder (coprime_pow_ordCompl_factorial hr n) 1 0).2.2

theorem proPartExponent_modEq_one {r : ℕ} (hr : r.Prime) {N n : ℕ} (h : N ≤ n) :
    ProPartExponent hr n ≡ 1 [MOD r ^ N] :=
  (proPartExponent_one hr n).of_dvd (pow_dvd_pow r h)

theorem ordProj_dvd_and_ordCompl_dvd_factorial {r : ℕ} (hr : r.Prime) {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ordProj[r] d ∣ r ^ n ∧ ordCompl[r] d ∣ ordCompl[r] n.factorial ∧
      Nat.Coprime (ordProj[r] d) (ordCompl[r] d) := by
  have hd0 : d ≠ 0 := by omega
  have hcop : Nat.Coprime r (ordCompl[r] d) := Nat.coprime_ordCompl hr hd0
  refine ⟨?_, ?_, hcop.pow_left _⟩
  · apply pow_dvd_pow
    have h1 : ordProj[r] d ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d r)
    have h2 : d.factorization r < r ^ d.factorization r := Nat.lt_pow_self hr.one_lt
    omega
  · have hdf : d ∣ n.factorial := Nat.dvd_factorial (by omega) hdn
    have hc : ordCompl[r] d ∣ n.factorial :=
      (Nat.ordCompl_dvd d r).trans hdf
    rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial r] at hc
    exact (Nat.Coprime.dvd_of_dvd_mul_left (hcop.symm.pow_right _) hc)

theorem proPartExponent_modEq {r : ℕ} (hr : r.Prime) {d n m : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hdm : d ≤ m) : ProPartExponent hr n ≡ ProPartExponent hr m [MOD d] := by
  obtain ⟨a1, a2, a3⟩ := ordProj_dvd_and_ordCompl_dvd_factorial hr hd hdn
  obtain ⟨b1, b2, -⟩ := ordProj_dvd_and_ordCompl_dvd_factorial hr hd hdm
  rw [← Nat.ordProj_mul_ordCompl_eq_self d r]
  refine (Nat.modEq_and_modEq_iff_modEq_mul a3).mp ⟨?_, ?_⟩
  · exact ((proPartExponent_one hr n).of_dvd a1).trans ((proPartExponent_one hr m).of_dvd b1).symm
  · have h1 : ProPartExponent hr n ≡ 0 [MOD ordCompl[r] d] :=
      Nat.modEq_zero_iff_dvd.mpr (a2.trans (proPartExponent_zero hr n))
    have h2 : ProPartExponent hr m ≡ 0 [MOD ordCompl[r] d] :=
      Nat.modEq_zero_iff_dvd.mpr (b2.trans (proPartExponent_zero hr m))
    exact h1.trans h2.symm

theorem dvd_proPartExponent_mul_pow {r : ℕ} (hr : r.Prime) {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    d ∣ ProPartExponent hr n * r ^ n := by
  obtain ⟨a1, a2, a3⟩ := ordProj_dvd_and_ordCompl_dvd_factorial hr hd hdn
  rw [← Nat.ordProj_mul_ordCompl_eq_self d r]
  exact a3.mul_dvd_of_dvd_of_dvd (a1.trans (dvd_mul_left _ _))
    ((a2.trans (proPartExponent_zero hr n)).trans (dvd_mul_right _ _))

end G
end PadicSections
