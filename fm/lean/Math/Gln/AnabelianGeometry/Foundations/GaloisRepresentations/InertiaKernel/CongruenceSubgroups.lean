import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.DeterminantAndTrace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open FunctionFieldLFunctionRoots

section

variable {l : ℕ} [Fact l.Prime]

def EntriesNormLePow (l : ℕ) [Fact l.Prime] (m : ℕ) (A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ i k, ‖A i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ m

theorem entriesNormLePow_zero (m : ℕ) : EntriesNormLePow l m 0 := fun i k => by simp

theorem entriesNormLePow_one : EntriesNormLePow l 0 1 := fun i k => by
  rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp

theorem entriesNormLePow_add {m : ℕ} {A B : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hA : EntriesNormLePow l m A)
    (hB : EntriesNormLePow l m B) : EntriesNormLePow l m (A + B) := fun i k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i k) (hB i k))

theorem entriesNormLePow_neg {m : ℕ} {A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hA : EntriesNormLePow l m A) :
    EntriesNormLePow l m (-A) := fun i k => by rw [Matrix.neg_apply, norm_neg]; exact hA i k

theorem entriesNormLePow_mono {m k : ℕ} (hmk : m ≤ k) {A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)}
    (hA : EntriesNormLePow l k A) : EntriesNormLePow l m A := fun i j =>
  (hA i j).trans (pow_le_pow_of_le_one (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l).le hmk)

theorem entriesNormLePow_mul {m k : ℕ} {A B : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hA : EntriesNormLePow l m A)
    (hB : EntriesNormLePow l k B) : EntriesNormLePow l (m + k) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
  rw [norm_mul, pow_add]
  exact mul_le_mul (hA i x) (hB x j) (norm_nonneg _) (by positivity)

theorem entriesNormLePow_nsmul {m : ℕ} {A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hA : EntriesNormLePow l m A) :
    EntriesNormLePow l (m + 1) (l • A) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul, norm_mul, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)

theorem entriesNormLePow_sum {m : ℕ} (s : Finset ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))
    (hf : ∀ i ∈ s, EntriesNormLePow l m (f i)) : EntriesNormLePow l m (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using entriesNormLePow_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact entriesNormLePow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem entriesNormLePow_pow0 {A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hA : EntriesNormLePow l 0 A) (k : ℕ) :
    EntriesNormLePow l 0 (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact entriesNormLePow_one
  | succ k ih => rw [pow_succ]; exact entriesNormLePow_mul ih hA

theorem entriesNormLePow_pow_prime_sub_one {m : ℕ} (hm : 1 ≤ m) {x : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)}
    (hx0 : EntriesNormLePow l 0 x) (hu : EntriesNormLePow l m (x - 1)) : EntriesNormLePow l (m + 1) (x ^ l - 1) := by
  have hi : ∀ i : ℕ, EntriesNormLePow l m (x ^ i - 1) := by
    intro i
    rw [← geom_sum_mul]
    have := entriesNormLePow_mul (entriesNormLePow_sum (Finset.range i) (fun t => x ^ t)
      (fun t _ => entriesNormLePow_pow0 hx0 t)) hu
    rwa [zero_add] at this
  have e : x ^ l - 1 = (∑ i ∈ Finset.range l, (x ^ i - 1)) * (x - 1) + l • (x - 1) := by
    rw [← geom_sum_mul, Finset.sum_sub_distrib, sub_mul, Finset.sum_const,
      Finset.card_range, smul_mul_assoc, one_mul]
    abel
  rw [e]
  refine entriesNormLePow_add ?_ (entriesNormLePow_nsmul hu)
  refine entriesNormLePow_mono (by omega : m + 1 ≤ m + m) ?_
  exact entriesNormLePow_mul (entriesNormLePow_sum _ _ fun i _ => hi i) hu

theorem entriesNormLePow_pow_prime_pow_sub_one {x : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hx0 : EntriesNormLePow l 0 x)
    (hu : EntriesNormLePow l 2 (x - 1)) (c : ℕ) : EntriesNormLePow l (c + 2) (x ^ (l ^ c) - 1) := by
  induction c with
  | zero => simpa using hu
  | succ c ih =>
    rw [pow_succ, pow_mul, show c + 1 + 2 = (c + 2) + 1 by omega]
    exact entriesNormLePow_pow_prime_sub_one (by omega) (entriesNormLePow_pow0 hx0 _) ih

end

end G
end PadicSections
