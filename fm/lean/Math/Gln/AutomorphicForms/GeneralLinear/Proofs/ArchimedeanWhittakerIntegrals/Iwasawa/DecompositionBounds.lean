import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem norm_entry_le_one_of_unitary (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) (a b : Fin n) : ‖o.val a b‖ ≤ 1 := by
  have h := congrFun (congrFun ho a) a
  simp only [mul_apply, conjTranspose_apply, one_apply_eq, RCLike.star_def, RCLike.mul_conj] at h
  have h2 : ∑ c, ‖o.val a c‖ ^ 2 = 1 := by
    have : ((∑ c, ‖o.val a c‖ ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by push_cast; exact h
    exact RCLike.ofReal_injective this
  have h3 : ‖o.val a b‖ ^ 2 ≤ ∑ c, ‖o.val a c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖o.val a c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ b)
  rw [h2] at h3
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h3

theorem mul_bd (A Bm : Matrix (Fin n) (Fin n) 𝕜) (C : ℝ) (hC : 0 ≤ C) (h : ∀ a b, ‖A a b‖ * ‖Bm b a‖ ≤ C) (j : Fin n) :
    ‖(A * Bm) j j‖ ≤ n * C := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖A j c * Bm c j‖ ≤ ∑ _c : Fin n, C := Finset.sum_le_sum fun c _ => by rw [norm_mul]; exact h j c
    _ = _ := by simp

theorem zval (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (a b : Fin n) : (y * dg t).val a b = y.val a b * (t b).val := by
  simp [dg, mul_diagonal]

theorem inv_unipotent_mul_diagonal_apply_mul (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) (j : Fin n) : (y * dg t)⁻¹.val j j * (t j).val = 1 := by
  have hT : BlockTriangular (y * dg t).val id := by
    intro a b hab
    replace hab : b < a := hab
    rw [zval, hy a b (le_of_lt hab), if_neg (ne_of_gt hab), zero_mul]
  have hI : BlockTriangular ((y * dg t).val)⁻¹ id := blockTriangular_inv_of_blockTriangular hT
  rw [← Matrix.coe_units_inv] at hI
  have h := congrFun (congrFun (y * dg t).inv_val j) j
  rw [one_apply_eq, mul_apply, Finset.sum_eq_single j] at h
  · rw [zval, hy j j le_rfl, if_pos rfl, one_mul] at h
    exact h
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h1 | h1
    · have : (y * dg t)⁻¹.val j c = 0 := hI h1
      show (y * dg t)⁻¹.val j c * _ = 0
      rw [this, zero_mul]
    · rw [hT h1, mul_zero]
  · simp

theorem main : IwasawaHeightBound := by
  intro 𝕜 _ n
  refine ⟨n ^ n + n, fun X y o t C hC hy ho hX hB => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hoi : o⁻¹.val = o.val.conjTranspose := by
    rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_right_inv ho
  have hZ : y * dg t = X * o⁻¹ := by rw [hX]; group
  have hZi : (y * dg t)⁻¹ = o * X⁻¹ := by rw [hZ]; group
  have h1 : ∀ j, ‖(t j).val‖ ≤ n * C := by
    intro j
    have e : (t j).val = (X.val * o⁻¹.val) j j := by
      rw [← Units.val_mul, ← hZ, zval, hy j j le_rfl, if_pos rfl, one_mul]
    rw [e]
    refine mul_bd _ _ C hC0 (fun a b => ?_) j
    rw [hoi, conjTranspose_apply, norm_star]
    calc _ ≤ C * 1 := mul_le_mul (hB a b).1 (norm_entry_le_one_of_unitary o ho _ _) (norm_nonneg _) hC0
      _ = C := mul_one _
  have h2 : ∀ j, ‖(t j).val‖⁻¹ ≤ n * C := by
    intro j
    have e := inv_unipotent_mul_diagonal_apply_mul y t hy j
    have e2 : ‖(t j).val‖⁻¹ = ‖(o.val * X⁻¹.val) j j‖ := by
      rw [← Units.val_mul, ← hZi, eq_comm]
      apply eq_inv_of_mul_eq_one_left
      rw [← norm_mul, e, norm_one]
    rw [e2]
    refine mul_bd _ _ C hC0 (fun a b => ?_) j
    calc _ ≤ 1 * C := mul_le_mul (norm_entry_le_one_of_unitary o ho _ _) (hB b a).2 (norm_nonneg _) zero_le_one
      _ = C := one_mul _
  unfold hgt
  calc ∏ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ ∏ _j : Fin n, ((n : ℝ) * C) :=
        Finset.prod_le_prod₀ (fun j _ => le_max_of_le_left (norm_nonneg _)) (fun j _ => max_le (h1 j) (h2 j))
    _ = (n : ℝ) ^ n * C ^ n := by simp [mul_pow]
    _ ≤ ((n ^ n + n : ℕ) : ℝ) * C ^ (n ^ n + n) := by
      have a : C ^ n ≤ C ^ (n ^ n + n) := pow_le_pow_right₀ hC (by omega)
      have b : (n : ℝ) ^ n ≤ ((n ^ n + n : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      gcongr

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBound
