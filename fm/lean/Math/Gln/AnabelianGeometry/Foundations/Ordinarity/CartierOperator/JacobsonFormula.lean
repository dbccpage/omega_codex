import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open Finset

namespace JacobsonFormula

variable {k F : Type u} [CommRing k] [Field F] [Algebra k F]

def sh (f : ℕ → F) : ℕ → F
  | 0 => 0
  | m + 1 => f m

def bb (δ : Derivation k F F) (x : F) : ℕ → ℕ → F
  | 0 => fun m => if m = 0 then 1 else 0
  | n + 1 => fun m => δ (bb δ x n m) + x * sh (bb δ x n) m

variable (δ : Derivation k F F) (x : F)

theorem jacobsonCoeff_succ (n m : ℕ) : bb δ x (n + 1) m = δ (bb δ x n m) + x * sh (bb δ x n) m := rfl

theorem sh_succ (f : ℕ → F) (m : ℕ) : sh f (m + 1) = f m := rfl

theorem sh_zero (f : ℕ → F) : sh f 0 = 0 := rfl

theorem jacobsonCoeff_eq_zero_of_lt : ∀ n m : ℕ, n < m → bb δ x n m = 0 := by
  intro n
  induction n with
  | zero => intro m hm; simp [bb]; omega
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [jacobsonCoeff_succ, sh_succ, ih (m + 1) (by omega), ih m (by omega), map_zero, mul_zero, add_zero]

theorem jacobsonCoeff_diag : ∀ n : ℕ, bb δ x n n = x ^ n := by
  intro n
  induction n with
  | zero => simp [bb]
  | succ n ih => rw [jacobsonCoeff_succ, sh_succ, ih, jacobsonCoeff_eq_zero_of_lt δ x n (n + 1) (by omega), map_zero, zero_add, pow_succ']

theorem jacobsonCoeff_succ_zero : ∀ n : ℕ, bb δ x (n + 1) 0 = 0 := by
  intro n
  induction n with
  | zero => simp [bb, sh]
  | succ n ih => rw [jacobsonCoeff_succ, sh_zero, ih, map_zero, mul_zero, add_zero]

theorem iter_sum : ∀ n : ℕ, (fun g => δ g + x * g)^[n] 1 = ∑ m ∈ range (n + 1), bb δ x n m := by
  intro n
  induction n with
  | zero => simp [bb]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [jacobsonCoeff_succ, sum_add_distrib, ← mul_sum, map_sum]
    rw [sum_range_succ (fun m => δ (bb δ x n m)) (n + 1), jacobsonCoeff_eq_zero_of_lt δ x n (n + 1) (by omega), map_zero, add_zero,
      sum_range_succ' (fun m => sh (bb δ x n) m) (n + 1)]
    simp [sh_succ, sh_zero]

theorem der_natmul (c : ℕ) (y : F) : δ ((c : F) * y) = (c : F) * δ y := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

theorem der_mul (a b : F) : δ (a * b) = a * δ b + b * δ a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]


theorem jacobsonCoeff_zero_zero : bb δ x 0 0 = 1 := by simp [bb]

theorem jacobsonCoeff_zero_succ (m : ℕ) : bb δ x 0 (m + 1) = 0 := by simp [bb]

theorem key (n : ℕ) : ∀ m : ℕ, (m : F) * bb δ x (n + 1) m =
    ∑ p ∈ antidiagonal n, ((n + 1).choose (p.1 + 1) : F) * ((⇑δ)^[p.1] x * sh (bb δ x p.2) m) := by
  induction n with
  | zero =>
    intro m
    rcases m with _ | _ | m
    · simp [sh_zero]
    · simp [bb, sh]
    · simp [bb, sh]
  | succ n ih =>
    intro m
    rcases m with _ | m
    · simp [sh_zero]
    · have h1 := ih (m + 1)
      have h2 := ih m
      simp only [sh_succ] at h1
      have eB : ∑ p ∈ antidiagonal (n + 1), ((n + 1).choose p.1 : F) * ((⇑δ)^[p.1] x * bb δ x p.2 m)
          = x * bb δ x (n + 1) m + ∑ p ∈ antidiagonal n,
              ((n + 1).choose (p.1 + 1) : F) * ((⇑δ)^[p.1 + 1] x * bb δ x p.2 m) := by
        rw [Finset.Nat.sum_antidiagonal_succ]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq]
      have eA : ∑ p ∈ antidiagonal (n + 1), ((n + 1).choose (p.1 + 1) : F) * ((⇑δ)^[p.1] x * bb δ x p.2 m)
          = ∑ p ∈ antidiagonal n, ((n + 1).choose (p.1 + 1) : F) *
              ((⇑δ)^[p.1] x * (δ (bb δ x p.2 m) + x * sh (bb δ x p.2) m)) := by
        rw [Finset.Nat.sum_antidiagonal_succ']
        simp [jacobsonCoeff_succ]
      have e2 : ((m + 1 : ℕ) : F) * (x * bb δ x (n + 1) m) = x * bb δ x (n + 1) m +
          x * ∑ p ∈ antidiagonal n, ((n + 1).choose (p.1 + 1) : F) * ((⇑δ)^[p.1] x * sh (bb δ x p.2) m) := by
        rw [← h2]; push_cast; ring
      have eC : ∑ p ∈ antidiagonal (n + 1), ((n + 1 + 1).choose (p.1 + 1) : F) *
            ((⇑δ)^[p.1] x * sh (bb δ x p.2) (m + 1))
          = ∑ p ∈ antidiagonal (n + 1), ((n + 1).choose p.1 : F) * ((⇑δ)^[p.1] x * bb δ x p.2 m)
            + ∑ p ∈ antidiagonal (n + 1), ((n + 1).choose (p.1 + 1) : F) * ((⇑δ)^[p.1] x * bb δ x p.2 m) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro p _
        rw [sh_succ, Nat.choose_succ_succ' (n + 1) p.1]; push_cast; ring
      rw [eC, eB, eA, jacobsonCoeff_succ, sh_succ, mul_add, ← der_natmul, h1, map_sum, e2, mul_sum]
      rw [add_left_comm, add_assoc]
      congr 1
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [der_natmul, der_mul, Function.iterate_succ_apply']
      ring

theorem iter_q (q : ℕ) [CharP F q] (hq : q.Prime) :
    (fun g => δ g + x * g)^[q] 1 = x ^ q + (⇑δ)^[q - 1] x := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have hchoose : ∀ i, i < n → (((n + 1).choose (i + 1) : ℕ) : F) = 0 := by
    intro i hi
    rw [CharP.cast_eq_zero_iff F (n + 1)]
    exact hq.dvd_choose_self (by omega) (by omega)
  have hsum : ∀ m : ℕ, (m : F) * bb δ x (n + 1) m = (⇑δ)^[n] x * sh (bb δ x 0) m := by
    intro m
    rw [key, Finset.sum_eq_single (n, 0)]
    · simp
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 < n := by
        rcases p with ⟨a, b⟩
        simp only [Ne, Prod.mk.injEq] at hne
        simp only at hp ⊢
        omega
      rw [hchoose p.1 this, zero_mul]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  rw [iter_sum, Finset.sum_range_succ, jacobsonCoeff_diag, Nat.add_sub_cancel]
  rw [Finset.sum_eq_single 1]
  · have h := hsum 1
    rw [Nat.cast_one, one_mul, sh_succ, jacobsonCoeff_zero_zero, mul_one] at h
    rw [h, add_comm]
  · intro m hm hne
    rcases m with _ | m
    · exact jacobsonCoeff_succ_zero δ x n
    · have hm' : m + 1 < n + 1 := Finset.mem_range.1 hm
      have h := hsum (m + 1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [sh_succ, jacobsonCoeff_zero_succ, mul_zero] at h
      have hc : ((m' + 1 + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F (n + 1)]
        intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact (mul_eq_zero.1 h).resolve_left hc
  · intro h; exfalso; exact h (Finset.mem_range.2 (by have := hq.two_le; omega))

end JacobsonFormula

end Z
end PadicSections
