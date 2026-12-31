import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.FrobeniusConjugates

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace RootProductPeriodSum

lemma coeff1_prod {K : Type} [Field K] (s : Multiset K) (hs : (0 : K) ∉ s) :
    ((s.map fun r => X - C r).prod).coeff 1 =
      -((s.map fun r => X - C r).prod).coeff 0 * (s.map fun r => r⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have ha : a ≠ 0 := fun h => hs (h ▸ Multiset.mem_cons_self _ _)
    have hs' : (0 : K) ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [mul_comm (X - C a), coeff_mul_X_sub_C, mul_coeff_zero, ih hs']
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    field_simp
    ring

lemma sum_period {M : Type} [AddCommMonoid M] (g : ℕ → M) (d : ℕ)
    (hg : ∀ j i, g (d * j + i) = g i) (k : ℕ) :
    ∑ i ∈ Finset.range (d * k), g i = k • ∑ i ∈ Finset.range d, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hg k i)

lemma prod_period {M : Type} [CommMonoid M] (g : ℕ → M) (d : ℕ)
    (hg : ∀ j i, g (d * j + i) = g i) (k : ℕ) :
    ∏ i ∈ Finset.range (d * k), g i = (∏ i ∈ Finset.range d, g i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => hg k i)

variable {F : Type} [Field F] [Fintype F]

lemma roots_sum (x : AlgebraicClosure F) :
    ∑ i ∈ Finset.range (minpoly F x).natDegree, x ^ (Fintype.card F ^ i) =
      -algebraMap F _ (minpoly F x).nextCoeff := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) x)
  have hs := IsAlgClosed.splits ((minpoly F x).map (algebraMap F (AlgebraicClosure F)))
  have e := hs.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _)
  rw [nextCoeff_map (algebraMap F _).injective, FrobeniusOrbitRoots.roots_eq] at e
  rw [e, neg_neg]
  rfl

lemma roots_prod (x : AlgebraicClosure F) :
    ∏ i ∈ Finset.range (minpoly F x).natDegree, x ^ (Fintype.card F ^ i) =
      (-1) ^ (minpoly F x).natDegree * algebraMap F _ ((minpoly F x).coeff 0) := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) x)
  have hs := IsAlgClosed.splits ((minpoly F x).map (algebraMap F (AlgebraicClosure F)))
  have e := hs.coeff_zero_eq_prod_roots_of_monic (hm.map _)
  rw [coeff_map, natDegree_map, FrobeniusOrbitRoots.roots_eq] at e
  rw [e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp
  rfl

lemma roots_inv (x : AlgebraicClosure F) (hx : x ≠ 0) :
    ∑ i ∈ Finset.range (minpoly F x).natDegree, (x ^ (Fintype.card F ^ i))⁻¹ =
      -algebraMap F _ ((minpoly F x).coeff 1 / (minpoly F x).coeff 0) := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) x)
  have hs := IsAlgClosed.splits ((minpoly F x).map (algebraMap F (AlgebraicClosure F)))
  have e := hs.eq_prod_roots_of_monic (hm.map _)
  rw [FrobeniusOrbitRoots.roots_eq] at e
  have h0 : (0 : AlgebraicClosure F) ∉ (Multiset.range (minpoly F x).natDegree).map
      fun i => x ^ (Fintype.card F ^ i) := by
    intro h
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h
    exact hx (pow_eq_zero_iff (by positivity) |>.mp hi)
  have c1 := coeff1_prod _ h0
  rw [← e, coeff_map, coeff_map, Multiset.map_map] at c1
  have hp := roots_prod x
  have hne : algebraMap F (AlgebraicClosure F) ((minpoly F x).coeff 0) ≠ 0 := by
    intro h0'
    rw [h0', mul_zero] at hp
    rw [Finset.prod_eq_zero_iff] at hp
    obtain ⟨i, -, hi⟩ := hp
    exact hx (pow_eq_zero_iff (by positivity) |>.mp hi)
  rw [map_div₀, c1]
  field_simp
  rfl

end RootProductPeriodSum
end G
end PadicSections
