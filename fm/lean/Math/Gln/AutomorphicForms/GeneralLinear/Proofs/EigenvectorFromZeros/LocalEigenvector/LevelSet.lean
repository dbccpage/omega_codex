import Mathlib

open Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

variable {K : Type} [NormedField K] [IsUltrametricDist K] {m : ℕ}

def IsIntegralLastRowNear (c : ℝ) (x : Fin (m + 1) → Fin (m + 1) → K) : Prop :=
  (∀ a b, ‖x a b‖ ≤ 1) ∧ ∀ b, ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ c

def LastRowLevelSet (c : ℝ) : Set (Fin (m + 1) → Fin (m + 1) → K) := {x | IsIntegralLastRowNear c x ∧ ‖(of x).det‖ = 1}

theorem norm_det_le {n : ℕ} (x : Matrix (Fin n) (Fin n) K) (h : ∀ a b, ‖x a b‖ ≤ 1) : ‖x.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖Equiv.Perm.sign σ • ∏ i, x (σ i) i‖ = ‖∏ i, x (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [this, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

theorem PO_matrix_mul {c : ℝ} {x y : Fin (m + 1) → Fin (m + 1) → K} (hx : IsIntegralLastRowNear c x) (hy : IsIntegralLastRowNear c y) :
    IsIntegralLastRowNear c (fun a b => (of x * of y) a b) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hx.2 0)
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · change ‖(of x * of y) a b‖ ≤ 1
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul]; exact mul_le_one₀ (hx.1 _ _) (norm_nonneg _) (hy.1 _ _)
  · have e : (of x * of y) (Fin.last m) b - (if b = Fin.last m then 1 else 0)
        = (∑ j, (x (Fin.last m) j - if j = Fin.last m then 1 else 0) * y j b) + (y (Fin.last m) b - if b = Fin.last m then 1 else 0) := by
      rw [Matrix.mul_apply]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, of_apply]
      ring
    change ‖(of x * of y) (Fin.last m) b - (if b = Fin.last m then 1 else 0)‖ ≤ c
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hy.2 b))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun j _ => ?_
    rw [norm_mul]
    calc _ ≤ c * 1 := mul_le_mul (hx.2 j) (hy.1 _ _) (norm_nonneg _) hc
      _ = c := mul_one c

theorem isOpen_le (f : (Fin (m + 1) → Fin (m + 1) → K) → K) (hf : Continuous f) {c : ℝ} (hc : c ≠ 0) : IsOpen {x | ‖f x‖ ≤ c} := by
  have : {x | ‖f x‖ ≤ c} = f ⁻¹' Metric.closedBall 0 c := by ext x; simp
  rw [this]; exact (IsUltrametricDist.isOpen_closedBall _ hc).preimage hf

theorem cont_det : Continuous fun x : Fin (m + 1) → Fin (m + 1) → K => (of x).det :=
  Continuous.matrix_det continuous_id

theorem isOpen_lastRowLevelSet {c : ℝ} (hc : c ≠ 0) : IsOpen (LastRowLevelSet c : Set (Fin (m + 1) → Fin (m + 1) → K)) := by
  have e : (LastRowLevelSet c : Set (Fin (m + 1) → Fin (m + 1) → K)) = ((⋂ a, ⋂ b, {x | ‖x a b‖ ≤ 1}) ∩
      ⋂ b, {x | ‖x (Fin.last m) b - if b = Fin.last m then 1 else 0‖ ≤ c}) ∩ {x | ‖(of x).det‖ = 1} := by
    ext x; simp [LastRowLevelSet, IsIntegralLastRowNear]
  rw [e]
  refine ((isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_le _ (by fun_prop) one_ne_zero).inter
    (isOpen_iInter_of_finite fun b => isOpen_le _ (by fun_prop) hc)).inter ?_
  have : {x : Fin (m + 1) → Fin (m + 1) → K | ‖(of x).det‖ = 1} = (fun x => (of x).det) ⁻¹' Metric.sphere 0 1 := by ext x; simp
  rw [this]; exact (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage cont_det

theorem one_mem_lastRowLevelSet {c : ℝ} (hc : 0 ≤ c) : (fun a b => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) a b) ∈ (LastRowLevelSet c : Set (Fin (m + 1) → Fin (m + 1) → K)) := by
  refine ⟨⟨fun a b => ?_, fun b => ?_⟩, ?_⟩
  · change ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) a b‖ ≤ 1
    rw [Matrix.one_apply]; split_ifs <;> simp
  · change ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) b - (if b = Fin.last m then 1 else 0)‖ ≤ c
    rw [Matrix.one_apply]; simp only [eq_comm (a := Fin.last m)]; simpa using hc
  · have : (of fun a b => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) a b) = 1 := rfl
    rw [this]; simp

theorem KS_subset_closedBall {c : ℝ} : (LastRowLevelSet c : Set (Fin (m + 1) → Fin (m + 1) → K)) ⊆ Metric.closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a; rw [pi_norm_le_iff_of_nonneg zero_le_one]; exact hx.1.1 a

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
