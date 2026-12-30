import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ColumnDeterminant.CoefficientRecursion

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients

variable {R : Type} [Ring R]

def OrderedFactorProduct {n : ℕ} (p : Fin n → Prop) (x : Fin n → R) : R[X] := ((List.finRange n).map fun b => fQ (p b) (x b)).prod

theorem Qn_succ_eq_fQ_mul {n : ℕ} (p : Fin (n + 1) → Prop) (x : Fin (n + 1) → R) :
    OrderedFactorProduct p x = fQ (p 0) (x 0) * OrderedFactorProduct (fun b => p b.succ) (fun b => x b.succ) := by
  unfold OrderedFactorProduct
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

theorem c0 {n : ℕ} (p : Fin n → Prop) (x : Fin n → R) : (OrderedFactorProduct p x).coeff 0 = if ∀ b, p b then 1 else 0 := by
  induction n with
  | zero => simp [OrderedFactorProduct]
  | succ n ih =>
    rw [Qn_succ_eq_fQ_mul, coeff_factor_mul_zero, ih]
    by_cases h : p 0 <;> simp [Fin.forall_fin_succ, h]

theorem c1 {n : ℕ} (p : Fin n → Prop) (x : Fin n → R) :
    (OrderedFactorProduct p x).coeff 1 = ∑ a, if ∀ b, b ≠ a → p b then x a else 0 := by
  induction n with
  | zero => simp [OrderedFactorProduct, coeff_one]
  | succ n ih =>
    rw [Qn_succ_eq_fQ_mul, coeff_factor_mul_succ, ih, c0, Fin.sum_univ_succ, add_comm]
    congr 1
    · simp [Fin.forall_fin_succ]
    · have hz : ∀ i : Fin n, ¬ (0 : Fin (n + 1)) = i.succ := fun i => (Fin.succ_ne_zero i).symm
      by_cases h : p 0 <;> simp [Fin.forall_fin_succ, h, hz]

theorem c2 {n : ℕ} (p : Fin n → Prop) (x : Fin n → R) :
    (OrderedFactorProduct p x).coeff 2 = ∑ a, ∑ c, if a < c ∧ ∀ b, b ≠ a → b ≠ c → p b then x a * x c else 0 := by
  induction n with
  | zero => simp [OrderedFactorProduct, coeff_one]
  | succ n ih =>
    rw [Qn_succ_eq_fQ_mul, coeff_factor_mul_succ, ih, c1, Fin.sum_univ_succ, add_comm]
    congr 1
    · rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp [Fin.forall_fin_succ]
    · have : ∀ a : Fin n, (∑ c : Fin (n + 1), if a.succ < c ∧ ∀ b, b ≠ a.succ → b ≠ c → p b then x a.succ * x c else 0) =
          if p 0 then ∑ c : Fin n, (if a < c ∧ ∀ b : Fin n, b ≠ a → b ≠ c → p b.succ then x a.succ * x c.succ else 0) else 0 := by
        intro a
        have hz : ∀ i : Fin n, ¬ (0 : Fin (n + 1)) = i.succ := fun i => (Fin.succ_ne_zero i).symm
        rw [Fin.sum_univ_succ]
        by_cases h : p 0 <;> simp [Fin.forall_fin_succ, h, hz]
      simp only [this]
      by_cases h : p 0 <;> simp [h]

end GeneralLinearForms.GodementJacquet.ColumnDeterminantCoefficients
