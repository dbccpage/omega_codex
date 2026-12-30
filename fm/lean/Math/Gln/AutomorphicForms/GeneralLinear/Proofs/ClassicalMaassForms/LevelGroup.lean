import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassLevelGroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem norm_sum_le_of_ultrametric {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ι : Type} (s : Finset ι) (f : ι → K) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_mul_sub_one_row_le {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (x y : Matrix (Fin n) (Fin n) K) (c : ℝ) (hc : 0 ≤ c) (a : Fin n)
    (hx : ∀ b, ‖(x - 1) a b‖ ≤ c) (hy : ∀ b, ‖(y - 1) a b‖ ≤ c) (hy1 : ∀ a b, ‖y a b‖ ≤ 1) (b : Fin n) : ‖(x * y - 1) a b‖ ≤ c := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  refine (hu _ _).trans (max_le (norm_sum_le_of_ultrametric hu _ _ c hc fun i _ => ?_) (hy b))
  rw [norm_mul]
  exact (mul_le_mul (hx i) (hy1 i b) (norm_nonneg _) hc).trans (by rw [mul_one])

theorem norm_inv_sub_one_row_le {K : Type} [NormedField K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (x y : Matrix (Fin n) (Fin n) K) (hxy : x * y = 1) (c : ℝ) (hc : 0 ≤ c) (a : Fin n)
    (hx : ∀ b, ‖(x - 1) a b‖ ≤ c) (hy1 : ∀ a b, ‖y a b‖ ≤ 1) (b : Fin n) : ‖(y - 1) a b‖ ≤ c := by
  have e : y - 1 = -((x - 1) * y) := by rw [sub_mul, one_mul, hxy]; abel
  rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  refine norm_sum_le_of_ultrametric hu _ _ c hc fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hx i) (hy1 i b) (norm_nonneg _) hc).trans (by rw [mul_one])

theorem main : ConverseTheoremPreliminaries.St_base → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_y1 := by
  intro hb hq n τ e R N
  have hu : ∀ (v : Pl ℚ) (x y : v.adicCompletion ℚ), ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun v x y => (((hb.bas ℚ).nrm v x).2.2 y).2
  have hko := (hb.cmp ℚ n).ko
  obtain ⟨q1, -, -, q4, -, -, -⟩ := hq n τ e
  have h1 : MemAdelicCongruenceGroup τ R N 1 := by
    refine ⟨by simp, fun v => ⟨by rw [map_one]; exact one_mem _, fun a _ b => by simp⟩⟩
  refine ⟨h1, fun g h hg hh => ⟨?_, fun v => ⟨?_, fun a ha b => ?_⟩⟩, fun g hg => ⟨?_, fun v => ⟨?_, fun a ha b => ?_⟩⟩, fun x hx => ?_, fun M κ hM hκ => ?_⟩
  · rw [map_mul, Units.val_mul, det_mul]; exact mul_pos hg.1 hh.1
  · rw [map_mul]; exact mul_mem (hg.2 v).1 (hh.2 v).1
  · rw [map_mul, Units.val_mul]
    exact norm_mul_sub_one_row_le (hu v) _ _ _ (norm_nonneg _) a ((hg.2 v).2 a ha) ((hh.2 v).2 a ha) (fun a b => ((hko v _).1 (hh.2 v).1 a b).1) b
  · have : (gr τ g).val.det * (gr τ g⁻¹).val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, det_one]
    exact (pos_iff_pos_of_mul_pos (by rw [this]; exact one_pos)).1 hg.1
  · rw [map_inv]; exact inv_mem (hg.2 v).1
  · refine norm_inv_sub_one_row_le (hu v) (gv v g).val _ ?_ _ (norm_nonneg _) a ((hg.2 v).2 a ha) (fun a b => ?_) b
    · rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    · exact ((hko v _).1 (by rw [map_inv]; exact inv_mem (hg.2 v).1) a b).1
  · refine ⟨by rw [(q1 x).1]; exact hx, fun v => ?_⟩
    rw [(q1 x).2 v]
    exact ⟨one_mem _, fun a _ b => by simp⟩
  · have hg1 : glInfiniteComponent κ = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1))
    have hr : gr τ κ = 1 := (q4 κ).2 hg1
    refine ⟨⟨by rw [hr]; simp, fun v => ⟨(hκ.2.2 v).1, fun a _ b => ?_⟩⟩, hr⟩
    have := (hκ.2.2 v).2 a b
    rwa [hM v] at this

end GeneralLinearForms.Proofs₂.MaassLevelGroup
