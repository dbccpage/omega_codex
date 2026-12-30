import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.MatrixNorm

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem entriesNormLe_sum {r : ℝ} (hr : 0 ≤ r) (s : Finset ℕ) (X : ℕ → Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))
    (h : ∀ i ∈ s, entriesNormLe r (X i)) : entriesNormLe r (∑ i ∈ s, X i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr (fun i hi => h i hi a b)

theorem entriesNormLe_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))
    (h : entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ m) (A - 1)) (i : ℕ) : entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ m) (A ^ i - 1) := by
  have hr1 : ‖(l : EllAdicAlgClosure l)‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) ellAdicAlgClosure_norm_ell_lt_one.le
  have hA : entriesNormLe 1 A := entriesNormLe_of_sub hr1 h
  induction i with
  | zero => intro a b; simp
  | succ i ih =>
    have : A ^ (i + 1) - 1 = A * (A ^ i - 1) + (A - 1) := by
      rw [pow_succ', mul_sub, mul_one]; abel
    rw [this]
    refine entriesNormLe_add₅ ?_ h
    have := entriesNormLe_mul₅ hA ih
    rwa [one_mul] at this

theorem entriesNormLe_pow_prime_sub_one {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))
    (h : entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ m) (A - 1)) : entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ (m + 1)) (A ^ l - 1) := by
  have hl1 : ‖(l : EllAdicAlgClosure l)‖ ≤ 1 := ellAdicAlgClosure_norm_ell_lt_one.le
  have hlm : ‖(l : EllAdicAlgClosure l)‖ ^ m ≤ ‖(l : EllAdicAlgClosure l)‖ := pow_le_of_le_one (norm_nonneg _) hl1 (by omega)
  set S := ∑ i ∈ Finset.range l, A ^ i
  have hS : S = (∑ i ∈ Finset.range l, (A ^ i - 1)) + l • (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; abel
  have hS1 : entriesNormLe ‖(l : EllAdicAlgClosure l)‖ (l • (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))) := by
    intro a b
    rw [Matrix.smul_apply, nsmul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (entriesNormLe_one₅ a b)
  have hSle : entriesNormLe ‖(l : EllAdicAlgClosure l)‖ S := by
    rw [hS]
    refine entriesNormLe_add₅ (entriesNormLe_mono₅ hlm ?_) hS1
    exact entriesNormLe_sum (by positivity) _ _ (fun i _ => entriesNormLe_pow_sub_one hm A h i)
  rw [← geom_sum_mul, pow_succ']
  exact entriesNormLe_mul₅ hSle h

theorem entriesNormLe_pow_prime_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l))
    (h : entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ m) (A - 1)) (n : ℕ) :
    entriesNormLe (‖(l : EllAdicAlgClosure l)‖ ^ (m + n)) (A ^ (l ^ n) - 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact entriesNormLe_pow_prime_sub_one (by omega) _ ih

end FunctionFieldLFunctionRoots
end G
end PadicSections
