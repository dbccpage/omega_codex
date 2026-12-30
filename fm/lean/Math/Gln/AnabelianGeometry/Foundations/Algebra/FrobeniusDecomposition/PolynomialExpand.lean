import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Dec0Poly

open Polynomial

theorem not_dvd_aux (q n i j : ℕ) (hi : i < q) (hj : j < q) (hij : i ≠ j) (hle : i ≤ n * q + j) :
    ¬ q ∣ n * q + j - i := by
  rintro ⟨t, ht⟩
  have h1 : n * q + j = q * t + i := by omega
  rcases lt_trichotomy t n with h | h | h
  · have : q * (t + 1) ≤ q * n := Nat.mul_le_mul_left q h
    nlinarith
  · subst h; apply hij; nlinarith
  · have : q * (n + 1) ≤ q * t := Nat.mul_le_mul_left q h
    nlinarith

theorem coeff_decomp {B : Type} [CommRing B] (q : ℕ) (hq : 0 < q) (c : Fin q → B[X]) (n : ℕ)
    (j : Fin q) :
    (∑ i, expand B q (c i) * X ^ (i : ℕ)).coeff (n * q + j) = (c j).coeff n := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_mul_X_pow', if_pos (by omega), Nat.add_sub_cancel, coeff_expand_mul hq]
  · intro i _ hij
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · rw [coeff_expand hq, if_neg]
      exact not_dvd_aux q n i j i.2 j.2 (fun h => hij (Fin.ext h)) hle
    · rfl
  · intro h; exact absurd (Finset.mem_univ j) h

theorem exists_decomp {B : Type} [CommRing B] (q : ℕ) (hq : 0 < q) (P : B[X]) :
    ∃ c : Fin q → B[X], P = ∑ i, expand B q (c i) * X ^ (i : ℕ) := by
  refine ⟨fun j => ∑ n ∈ Finset.range (P.natDegree + 1), monomial n (P.coeff (n * q + j)), ?_⟩
  ext k
  have hk : k = k / q * q + ((⟨k % q, Nat.mod_lt k hq⟩ : Fin q) : ℕ) := (Nat.div_add_mod' k q).symm
  rw [hk, coeff_decomp q hq, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq', ← hk]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    apply coeff_eq_zero_of_natDegree_lt
    have : k / q ≤ k := Nat.div_le_self k q
    omega

end Dec0Poly
end G
end PadicSections
