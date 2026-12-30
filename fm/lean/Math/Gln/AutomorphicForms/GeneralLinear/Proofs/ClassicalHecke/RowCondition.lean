import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.LaplaceEigenvalues.ClassicalInvariance

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeRowCondition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.ClassicalFormInvariance

section pure
variable {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {m : Type} [Fintype m] [DecidableEq m]
include hu

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem dot_le (u : m → K) (Y : Matrix m m K) (ν : ℝ) (b : m) (h1 : ∀ a, ‖u a‖ ≤ ν) (h2 : ∀ a b, ‖Y a b‖ ≤ 1) : ‖∑ a, u a * Y a b‖ ≤ ν ∨ IsEmpty m := by
  by_cases hm : IsEmpty m
  · exact Or.inr hm
  · left
    rw [not_isEmpty_iff] at hm
    obtain ⟨a0⟩ := hm
    refine sum_le hu _ _ ν ((norm_nonneg _).trans (h1 a0)) fun a _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (h1 a) (h2 a b) (norm_nonneg _) ((norm_nonneg _).trans (h1 a))).trans (mul_one ν).le

theorem dot_le' (u : m → K) (Y : Matrix m m K) (ν : ℝ) (b : m) (h1 : ∀ a, ‖u a‖ ≤ ν) (h2 : ∀ a b, ‖Y a b‖ ≤ 1) : ‖∑ a, u a * Y a b‖ ≤ ν :=
  (dot_le hu u Y ν b h1 h2).resolve_right fun h => h.false b

theorem row_mul (X Y : Matrix m m K) (c d : K) (ν : ℝ) (l : m) (hc : ‖c‖ ≤ 1) (hX : ∀ b, ‖(X - c • (1 : Matrix m m K)) l b‖ ≤ ν)
    (hY : ∀ b, ‖(Y - d • (1 : Matrix m m K)) l b‖ ≤ ν) (h2 : ∀ a b, ‖Y a b‖ ≤ 1) (b : m) : ‖(X * Y - (c * d) • (1 : Matrix m m K)) l b‖ ≤ ν := by
  have e : (X * Y - (c * d) • (1 : Matrix m m K)) l b = ∑ a, (X - c • (1 : Matrix m m K)) l a * Y a b + c * (Y - d • (1 : Matrix m m K)) l b := by
    have : X * Y - (c * d) • (1 : Matrix m m K) = (X - c • (1 : Matrix m m K)) * Y + c • (Y - d • (1 : Matrix m m K)) := by
      rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]
      abel
    rw [this, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  refine (hu _ _).trans (max_le (dot_le' hu _ Y ν b hX h2) ?_)
  rw [norm_mul]
  exact (mul_le_mul hc (hY b) (norm_nonneg _) zero_le_one).trans (one_mul ν).le

theorem row_inv (X X' : Matrix m m K) (c d : K) (ν : ℝ) (l : m) (hd : ‖d‖ ≤ 1) (hX : ∀ b, ‖(X - c • (1 : Matrix m m K)) l b‖ ≤ ν)
    (hi : X * X' = 1) (hcd : ‖1 - c * d‖ ≤ ν) (h2 : ∀ a b, ‖X' a b‖ ≤ 1) (b : m) : ‖(X' - d • (1 : Matrix m m K)) l b‖ ≤ ν := by
  have e : (X' - d • (1 : Matrix m m K)) l b = (1 - c * d) * X' l b + (-d) * ∑ a, (X - c • (1 : Matrix m m K)) l a * X' a b := by
    have : X' - d • (1 : Matrix m m K) = (1 - c * d) • X' + (-d) • ((X - c • (1 : Matrix m m K)) * X') := by
      rw [sub_mul, smul_mul_assoc, one_mul, hi, smul_sub, smul_smul, sub_smul, one_smul, neg_smul, neg_mul, neg_smul, mul_comm d c]
      abel
    rw [this, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul]
  rw [e]
  refine (hu _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul hcd (h2 l b) (norm_nonneg _) ((norm_nonneg _).trans hcd)).trans (mul_one ν).le
  · rw [norm_mul, norm_neg]
    exact (mul_le_mul hd (dot_le' hu _ X' ν b hX h2) (norm_nonneg _) zero_le_one).trans (one_mul ν).le

end pure

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.St_row := by
  intro hb hc _ _ n N v c d
  have hB := hb ℚ
  have hC := hc ℚ (n + 1)
  have hu : ∀ x y : v.adicCompletion ℚ, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((hB.nrm v x).2.2 y).2
  refine ⟨fun x y hx => ⟨fun hy => ⟨mul_mem hx.1 hy.1, fun b => ?_⟩, fun hcd => ⟨inv_mem hx.1, fun b => ?_⟩⟩, fun σ hσ => ⟨koZ hB hC v σ, fun b => ?_⟩⟩
  · rw [Units.val_mul, Int.cast_mul]
    exact row_mul hu _ _ _ _ _ _ (nInt hB v c) hx.2 hy.2 (fun a b => ((hC.ko v y).1 hy.1 a b).1) b
  · refine row_inv hu x.val _ c d _ _ (nInt hB v d) hx.2 (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) ?_
      (fun a b => ((hC.ko v x⁻¹).1 (inv_mem hx.1) a b).1) b
    obtain ⟨t, ht⟩ := hcd
    have e : (1 : v.adicCompletion ℚ) - c * d = -((N : v.adicCompletion ℚ) * t) := by
      have := congrArg (Int.cast : ℤ → v.adicCompletion ℚ) ht
      push_cast at this
      rw [← this]
      ring
    rw [e, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (nInt hB v t)
  · obtain ⟨t, ht⟩ := hσ b
    have e : ((gv v (specialLinearIntToAdelic σ)).val - (c : v.adicCompletion ℚ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (v.adicCompletion ℚ))) (Fin.last n) b
        = (((σ.val - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (Fin.last n) b : ℤ) : v.adicCompletion ℚ) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, gvZ hB, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
      split_ifs <;> simp
    rw [e, ht]
    push_cast
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (nInt hB v t)

end GeneralLinearForms.Proofs₂.HeckeRowCondition
