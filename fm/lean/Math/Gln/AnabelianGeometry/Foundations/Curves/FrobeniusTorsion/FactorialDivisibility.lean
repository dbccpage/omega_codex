import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.MatrixNewtonIdentities

noncomputable section

namespace PadicSections
namespace G
namespace FactorialCancellationMod

open Polynomial

theorem factKill {R : Type} [CommRing R] (n : ℕ) (f τ : ℕ → R) (h0 : f n = 0)
    (hs : ∀ k, 1 ≤ k → k ≤ n → (k : R) * f (n - k) =
      -∑ i ∈ Finset.range k, f (n - k + i + 1) * τ (i + 1)) :
    ∀ k, k ≤ n → (k.factorial : R) * f (n - k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [h0]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e := hs _ hk1 hk
    have hsum : (m.factorial : R) *
        ∑ i ∈ Finset.range (m + 1), f (n - (m + 1) + i + 1) * τ (i + 1) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (show m - i ≤ m by omega)
      have h2 := ih (m - i) (by omega) (by omega)
      rw [show n - (m + 1) + i + 1 = n - (m - i) by omega, hq, Nat.cast_mul]
      linear_combination ((q : R) * τ (i + 1)) * h2
    rw [Nat.factorial_succ, Nat.cast_mul]
    linear_combination (m.factorial : R) * e - hsum

theorem valKill (l c n : ℕ) (hl : l.Prime) (D : ℤ)
    (h : ((l ^ (c + padicValNat l n.factorial) : ℕ) : ℤ) ∣ (n.factorial : ℤ) * D) :
    ((l ^ c : ℕ) : ℤ) ∣ D := by
  have hf := Nat.ordProj_mul_ordCompl_eq_self n.factorial l
  have hcop := Nat.coprime_ordCompl hl (Nat.factorial_ne_zero n)
  rw [Nat.factorization_def _ hl] at hf hcop
  set v := padicValNat l n.factorial
  set u := n.factorial / l ^ v
  rw [← hf, pow_add] at h
  push_cast at h
  have hlv : ((l : ℤ) ^ v) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
  have h2 : (l : ℤ) ^ c ∣ (u : ℤ) * D := by
    rw [mul_comm ((l : ℤ) ^ c), mul_assoc] at h
    exact (mul_dvd_mul_iff_left hlv).1 h
  have hco : IsCoprime ((l ^ c : ℕ) : ℤ) (u : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left c hcop)
  push_cast at hco ⊢
  exact hco.dvd_of_dvd_mul_left h2

end FactorialCancellationMod
end G
end PadicSections
