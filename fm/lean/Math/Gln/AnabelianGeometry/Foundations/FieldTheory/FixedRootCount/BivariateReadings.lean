import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.LocalStatements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem map_sum_mul_pow_of_add_mul_on_set {A B : Type} [CommRing A] [CommRing B] (S : Set A) (f : A → B)
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (f1 : f 1 = 1)
    (fh : ∀ a ∈ S, ∀ b ∈ S, f (a + b) = f a + f b ∧ f (a * b) = f a * f b)
    (I : Finset ℕ) (a : ℕ → A) (b : A) (ha : ∀ i, a i ∈ S) (hb : b ∈ S) :
    (∑ i ∈ I, a i * b ^ i) ∈ S ∧ f (∑ i ∈ I, a i * b ^ i) = ∑ i ∈ I, f (a i) * f b ^ i := by
  classical
  have f0 : f 0 = 0 := by
    have := (fh 0 h0 0 h0).1
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have hpow : ∀ n : ℕ, b ^ n ∈ S ∧ f (b ^ n) = f b ^ n := by
    intro n
    induction n with
    | zero => simpa using ⟨h1, f1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact hmul _ ih.1 _ hb, ?_⟩
      rw [pow_succ, (fh _ ih.1 _ hb).2, ih.2, pow_succ]
  induction I using Finset.induction_on with
  | empty => simpa using ⟨h0, f0⟩
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hm : a i * b ^ i ∈ S := hmul _ (ha i) _ (hpow i).1
    refine ⟨hadd _ hm _ ih.1, ?_⟩
    rw [(fh _ hm _ ih.1).1, ih.2, (fh _ (ha i) _ (hpow i).1).2, (hpow i).2]

theorem mem_valuationSubring_of_pow_char_pow_eq {E : Type} [Field E] (p : ℕ) [Fact p.Prime] (W : ValuationSubring E) (a : E)
    (ha : ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a) : a ∈ W := by
  obtain ⟨k, hk, hak⟩ := ha
  by_cases a0 : a = 0
  · rw [a0]; exact W.zero_mem
  rcases W.mem_or_inv_mem a with h | h
  · exact h
  have h2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
  obtain ⟨M, hM⟩ : ∃ M, p ^ k = M + 2 := ⟨p ^ k - 2, by omega⟩
  rw [hM] at hak
  have h1 : a ^ (M + 1) = 1 := by
    have : a * a ^ (M + 1) = a * 1 := by rw [mul_one, ← pow_succ']; exact hak
    exact mul_left_cancel₀ a0 this
  have : a = (a⁻¹) ^ M := by
    rw [inv_pow]
    have : a * a ^ M = 1 := by rw [← pow_succ']; exact h1
    exact (eq_inv_of_mul_eq_one_left this)
  rw [this]
  exact W.pow_mem h M

theorem monic_and_natDegree_eq_of_coeff {A : Type} [CommRing A] [Nontrivial A] (F : A[X]) (d : ℕ)
    (hd : F.coeff d = 1) (hz : ∀ k, d < k → F.coeff k = 0) : F.Monic ∧ F.natDegree = d := by
  have hnd : F.natDegree = d := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.2 fun k hk => hz k (by exact_mod_cast hk)
    · exact le_natDegree_of_ne_zero (by rw [hd]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hnd, hd], hnd⟩

theorem coeff_sum_support_monomial {A B : Type} [Semiring A] [Semiring B] (P : A[X]) (c : A → B)
    (c0 : c 0 = 0) (k : ℕ) :
    (∑ n ∈ P.support, monomial n (c (P.coeff n))).coeff k = c (P.coeff k) := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, c0]

end G
end PadicSections

end
