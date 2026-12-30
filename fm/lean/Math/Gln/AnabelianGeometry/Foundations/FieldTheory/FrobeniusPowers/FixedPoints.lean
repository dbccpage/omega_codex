import Mathlib
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy.FiniteFieldEmbeddingPowers

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {C : Type} [Field C] {p : ℕ}

theorem pow_frobenius_mul_eq_self {y : C} {s : ℕ} (h : y ^ (p ^ s) = y) (q : ℕ) : y ^ (p ^ (s * q)) = y := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_frobenius_eq_pow_frobenius_mod {y : C} {s t : ℕ} (h : y ^ (p ^ s) = y) : y ^ (p ^ t) = y ^ (p ^ (t % s)) := by
  conv_lhs => rw [← Nat.mod_add_div t s, pow_add, pow_mul]
  have h2 : (y ^ (p ^ (t % s))) ^ (p ^ s) = y ^ (p ^ (t % s)) := by
    rw [← pow_mul, mul_comm, pow_mul, h]
  exact pow_frobenius_mul_eq_self h2 (t / s)

theorem eq_zero_of_frobenius_fixed_imp_of_lt [Fact p.Prime] [CharP C p] [IsAlgClosed C] {r s : ℕ} (hrs : r < s)
    (h : ∀ c : C, c ^ (p ^ s) = c → c ^ (p ^ r) = c) : r = 0 := by
  classical
  by_contra hr0
  have hp : p.Prime := Fact.out
  have hs1 : 1 < p ^ s := Nat.one_lt_pow (by omega) hp.one_lt
  have hr1 : 1 < p ^ r := Nat.one_lt_pow hr0 hp.one_lt
  have hP0 : (X ^ (p ^ s) - X : C[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero C hs1
  have hR0 : (X ^ (p ^ r) - X : C[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero C hr1
  have hsep : (X ^ (p ^ s) - X : C[X]).Separable :=
    galois_poly_separable p (p ^ s) (dvd_pow_self p (by omega))
  have hcard : Fintype.card ((X ^ (p ^ s) - X : C[X]).rootSet C) = p ^ s := by
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_sub_X_natDegree_eq C hs1
  have hsub : (X ^ (p ^ s) - X : C[X]).rootSet C ⊆ (X ^ (p ^ r) - X : C[X]).rootSet C := by
    intro c hc
    rw [mem_rootSet_of_ne hP0] at hc
    rw [mem_rootSet_of_ne hR0]
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at hc ⊢
    exact h c hc
  have hle := Set.ncard_le_ncard hsub (rootSet_finite _ _)
  have hle2 := ncard_rootSet_le (X ^ (p ^ r) - X : C[X]) C
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq C hr1] at hle2
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, hcard] at hle
  have := Nat.pow_lt_pow_right hp.one_lt hrs
  omega


theorem mod_eq_of_frobenius_pow_eq_on_fixed [Fact p.Prime] [CharP C p] [IsAlgClosed C] {s a b : ℕ} (hs : 1 ≤ s)
    (h : ∀ c : C, c ^ (p ^ s) = c → c ^ (p ^ a) = c ^ (p ^ b)) : a % s = b % s := by
  have key : ∀ a b : ℕ, a ≤ b → (∀ c : C, c ^ (p ^ s) = c → c ^ (p ^ a) = c ^ (p ^ b)) →
      a % s = b % s := by
    intro a b hab h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    have ht : ∀ c : C, c ^ (p ^ s) = c → c ^ (p ^ (t % s)) = c := by
      intro c hc
      have h1 := h c hc
      rw [pow_add, mul_comm, pow_mul] at h1
      have hinj := (iterateFrobenius C p a).injective
      have h2 : c ^ (p ^ t) = c := by
        apply hinj
        simp only [iterateFrobenius_def]
        exact h1.symm
      rw [← pow_frobenius_eq_pow_frobenius_mod hc, h2]
    have h0 := eq_zero_of_frobenius_fixed_imp_of_lt (Nat.mod_lt t (by omega)) ht
    rw [Nat.add_mod, h0, add_zero, Nat.mod_mod]
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab (fun c hc => (h c hc).symm)).symm

end G
end PadicSections
