import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] padicIntAlgebraOfPadicAlgebra isScalarTower_padicInt_padic₂

section

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]

def IsIntegralMultiplePow (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] (m : ℕ)
    (A : Matrix (Fin 2) (Fin 2) E) : Prop :=
  ∀ i j, IsIntegral ℤ_[l] (A i j / (l : E) ^ m)

theorem natCast_prime_ne_zero_of_padic_algebra : (l : E) ≠ 0 := by
  have h : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  intro h'
  apply h
  apply (algebraMap ℚ_[l] E).injective
  rw [map_natCast, map_zero]; exact h'

theorem isIntegral_padicInt_natCast₂ (n : ℕ) : IsIntegral ℤ_[l] (n : E) := by
  have : (n : E) = algebraMap ℤ_[l] E n := by rw [map_natCast]
  rw [this]; exact isIntegral_algebraMap

theorem isIntegralMultiplePow_zero (m : ℕ) : IsIntegralMultiplePow l E m 0 := fun i j => by
  simpa using (isIntegral_zero : IsIntegral ℤ_[l] (0 : E))

theorem isIntegralMultiplePow_zero_one : IsIntegralMultiplePow l E 0 1 := fun i j => by
  rw [pow_zero, div_one, Matrix.one_apply]
  split_ifs
  · exact isIntegral_one
  · exact isIntegral_zero

theorem isIntegralMultiplePow_add {m : ℕ} {A B : Matrix (Fin 2) (Fin 2) E}
    (hA : IsIntegralMultiplePow l E m A) (hB : IsIntegralMultiplePow l E m B) :
    IsIntegralMultiplePow l E m (A + B) := fun i j => by
  rw [Matrix.add_apply, add_div]; exact (hA i j).add (hB i j)

theorem isIntegralMultiplePow_sub {m : ℕ} {A B : Matrix (Fin 2) (Fin 2) E}
    (hA : IsIntegralMultiplePow l E m A) (hB : IsIntegralMultiplePow l E m B) :
    IsIntegralMultiplePow l E m (A - B) := fun i j => by
  rw [Matrix.sub_apply, sub_div]; exact (hA i j).sub (hB i j)

theorem isIntegralMultiplePow_mul {m n : ℕ} {A B : Matrix (Fin 2) (Fin 2) E}
    (hA : IsIntegralMultiplePow l E m A) (hB : IsIntegralMultiplePow l E n B) :
    IsIntegralMultiplePow l E (m + n) (A * B) := fun i j => by
  have hl := (natCast_prime_ne_zero_of_padic_algebra : (l : E) ≠ 0)
  have e : (A * B) i j / (l : E) ^ (m + n) =
      A i 0 / (l : E) ^ m * (B 0 j / (l : E) ^ n) + A i 1 / (l : E) ^ m * (B 1 j / (l : E) ^ n) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, pow_add]
    field_simp
  rw [e]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem isIntegralMultiplePow_of_le {m n : ℕ} (hmn : m ≤ n) {A : Matrix (Fin 2) (Fin 2) E}
    (hA : IsIntegralMultiplePow l E n A) : IsIntegralMultiplePow l E m A := fun i j => by
  have hl := (natCast_prime_ne_zero_of_padic_algebra : (l : E) ≠ 0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have e : A i j / (l : E) ^ m = A i j / (l : E) ^ (m + d) * (l : E) ^ d := by
    rw [pow_add]; field_simp
  rw [e]
  exact (hA i j).mul ((isIntegral_padicInt_natCast₂ l).pow d)

theorem isIntegralMultiplePow_succ_nsmul {m : ℕ} {A : Matrix (Fin 2) (Fin 2) E}
    (hA : IsIntegralMultiplePow l E m A) : IsIntegralMultiplePow l E (m + 1) (l • A) := fun i j => by
  have hl := (natCast_prime_ne_zero_of_padic_algebra : (l : E) ≠ 0)
  have e : (l • A) i j / (l : E) ^ (m + 1) = A i j / (l : E) ^ m := by
    rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ]; field_simp
  rw [e]; exact hA i j

theorem isIntegralMultiplePow_sum {m : ℕ} (s : Finset ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) E)
    (hf : ∀ i ∈ s, IsIntegralMultiplePow l E m (f i)) : IsIntegralMultiplePow l E m (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isIntegralMultiplePow_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegralMultiplePow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isIntegralMultiplePow_zero_pow {A : Matrix (Fin 2) (Fin 2) E} (hA : IsIntegralMultiplePow l E 0 A)
    (n : ℕ) : IsIntegralMultiplePow l E 0 (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isIntegralMultiplePow_zero_one
  | succ n ih => rw [pow_succ]; exact isIntegralMultiplePow_mul ih hA

theorem isIntegralMultiplePow_one_add_pow_sub_one {m : ℕ} (hm : 1 ≤ m) {u : Matrix (Fin 2) (Fin 2) E}
    (hu : IsIntegralMultiplePow l E m u) : IsIntegralMultiplePow l E (m + 1) ((1 + u) ^ l - 1) := by
  set x := 1 + u with hx
  have hx0 : IsIntegralMultiplePow l E 0 x :=
    isIntegralMultiplePow_add isIntegralMultiplePow_zero_one (isIntegralMultiplePow_of_le (Nat.zero_le m) hu)
  have hxu : x - 1 = u := by rw [hx]; abel
  have hi : ∀ i : ℕ, IsIntegralMultiplePow l E m (x ^ i - 1) := by
    intro i
    rw [← geom_sum_mul, hxu]
    have := isIntegralMultiplePow_mul (isIntegralMultiplePow_sum (Finset.range i) (fun t => x ^ t)
      (fun t _ => isIntegralMultiplePow_zero_pow hx0 t)) hu
    rwa [zero_add] at this
  have e : x ^ l - 1 = (∑ i ∈ Finset.range l, (x ^ i - 1)) * u + l • u := by
    rw [← geom_sum_mul, hxu, Finset.sum_sub_distrib, sub_mul, Finset.sum_const,
      Finset.card_range, smul_mul_assoc, one_mul]
    abel
  rw [e]
  refine isIntegralMultiplePow_add ?_ (isIntegralMultiplePow_succ_nsmul hu)
  refine isIntegralMultiplePow_of_le (by omega : m + 1 ≤ m + m) ?_
  exact isIntegralMultiplePow_mul (isIntegralMultiplePow_sum _ _ fun i _ => hi i) hu

def principalCongruenceSubgroup (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] (m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) E) where
  carrier := {g | IsIntegralMultiplePow l E m ((g : Matrix (Fin 2) (Fin 2) E) - 1) ∧
    IsIntegralMultiplePow l E m (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) - 1)}
  one_mem' := by
    simp only [Set.mem_setOf_eq, inv_one, Units.val_one, sub_self]
    exact ⟨isIntegralMultiplePow_zero m, isIntegralMultiplePow_zero m⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    have key : ∀ a b : Matrix (Fin 2) (Fin 2) E, IsIntegralMultiplePow l E m (a - 1) →
        IsIntegralMultiplePow l E m (b - 1) → IsIntegralMultiplePow l E m (a * b - 1) := by
      intro a b ha hb
      have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
      rw [e]
      exact isIntegralMultiplePow_add (isIntegralMultiplePow_add
        (isIntegralMultiplePow_of_le (Nat.le_add_right m m) (isIntegralMultiplePow_mul ha hb)) ha) hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact key _ _ hg1 hh1
    · rw [mul_inv_rev, Units.val_mul]; exact key _ _ hh2 hg2
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    exact ⟨h2, by rw [inv_inv]; exact h1⟩

theorem principalCongruenceSubgroup_mono {m n : ℕ} (h : m ≤ n) :
    principalCongruenceSubgroup l E n ≤ principalCongruenceSubgroup l E m :=
  fun _ hg => ⟨isIntegralMultiplePow_of_le h hg.1, isIntegralMultiplePow_of_le h hg.2⟩

theorem pow_mem_principalCongruenceSubgroup_succ {m : ℕ} (hm : 1 ≤ m) {g : Matrix.GeneralLinearGroup (Fin 2) E}
    (hg : g ∈ principalCongruenceSubgroup l E m) : g ^ l ∈ principalCongruenceSubgroup l E (m + 1) := by
  have f : ∀ a : Matrix (Fin 2) (Fin 2) E, IsIntegralMultiplePow l E m (a - 1) →
      IsIntegralMultiplePow l E (m + 1) (a ^ l - 1) := by
    intro a ha
    have := isIntegralMultiplePow_one_add_pow_sub_one hm ha
    rwa [add_sub_cancel] at this
  refine ⟨?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val]; exact f _ hg.1
  · rw [← inv_pow, Units.val_pow_eq_pow_val]; exact f _ hg.2

theorem pow_prime_pow_mem_principalCongruenceSubgroup {g : Matrix.GeneralLinearGroup (Fin 2) E}
    (hg : g ∈ principalCongruenceSubgroup l E 2) (n : ℕ) : g ^ (l ^ n) ∈ principalCongruenceSubgroup l E (n + 2) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [pow_succ, pow_mul, show n + 1 + 2 = (n + 2) + 1 by omega]
    exact pow_mem_principalCongruenceSubgroup_succ (by omega) ih

end

end G
end PadicSections
