import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedDatum

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Stable
open Localised
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {c e : (kv v)ˣ}

theorem integral_rows {j : ℕ} (g : Fin j → GLv v m) (F : (Fin j → Fin m → kv v) → ℂ) :
    ∫ x, F (fun i => x i ᵥ* (g i).val) ∂muM L.μ j m = (∏ i, ‖(g i).val.det‖⁻¹ : ℝ) * ∫ x, F x ∂muM L.μ j m := by
  have := L.self.haar
  have hc : ∀ M : Matrix (Fin m) (Fin m) (kv v), Measurable fun x : Fin m → kv v => x ᵥ* M := fun M => (Continuous.matrix_vecMul continuous_id continuous_const).measurable
  let T : (Fin j → Fin m → kv v) ≃ᵐ (Fin j → Fin m → kv v) :=
    { toFun x i := x i ᵥ* (g i).val
      invFun x i := x i ᵥ* (g i)⁻¹.val
      left_inv x := by ext1 i; simp only [vecMul_vecMul, Units.mul_inv, vecMul_one]
      right_inv x := by ext1 i; simp only [vecMul_vecMul, Units.inv_mul, vecMul_one]
      measurable_toFun := measurable_pi_iff.2 fun i => (hc _).comp (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.2 fun i => (hc _).comp (measurable_pi_apply i) }
  have d0 : ∀ i, (g i).val.det ≠ 0 := fun i => (GeneralLinearGroup.det (g i)).ne_zero
  have key : (∏ i, ENNReal.ofReal ‖(g i).val.det‖) • (muM L.μ j m).map T = muM L.μ j m := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have e : T ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun i => (· ᵥ* (g i).val) ⁻¹' s i := rfl
    rw [Measure.smul_apply, T.map_apply, e, muM, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := WeightedShifting.MatrixNormsChangeOfVariables.vec_map L.μ (WeightedShifting.MatrixNormsChangeOfVariables.scale L.self) (g i).valᵀ (by rw [det_transpose]; exact d0 i)
    simp only [mulVec_transpose, det_transpose] at h
    rw [← Measure.map_apply (hc _) (hs i), h, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), mul_inv_cancel₀ (norm_ne_zero_iff.2 (d0 i)),
      ENNReal.ofReal_one, one_mul]
  conv_rhs => rw [← key, integral_smul_measure, integral_map_equiv, ENNReal.toReal_prod, real_smul, ← mul_assoc, ← ofReal_mul, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun i _ => by rw [ENNReal.toReal_ofReal (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 (d0 i))], ofReal_one, one_mul]; rfl
theorem integral_scale {j : ℕ} (a : Fin j → (kv v)ˣ) (F : (Fin j → Fin m → kv v) → ℂ) :
    ∫ x, F (fun i => (a i).val • x i) ∂muM L.μ j m = (∏ i, ‖(a i).val‖⁻¹ ^ m : ℝ) * ∫ x, F x ∂muM L.μ j m := by
  have := integral_rows L (fun i => dg fun _ : Fin m => a i) F
  have e : ∀ i, (dg fun _ : Fin m => a i).val = diagonal fun _ => (a i).val := fun _ => rfl
  simp only [e, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, ← inv_pow] at this
  rw [← this]
  congr! 3 with x
  ext i k; simp [vecMul_diagonal, mul_comm]

theorem val_diagonalUnit_eq_diagonal (t : Fin n → (kv v)ˣ) : (dg t).val = diagonal fun i => (t i).val := rfl
theorem weyl_dg' (le : m ≤ n) (t : Fin n → (kv v)ˣ) : weylUnit _ le * dg t = dg (fun i => t (turn le i)) * weylUnit _ le := by
  ext i k
  rw [Units.val_mul, Units.val_mul, val_diagonalUnit_eq_diagonal, val_diagonalUnit_eq_diagonal, mul_diagonal, diagonal_mul, weylUnit_val, ← weyl_transpose, transpose_apply, weyl_apply le]
  split_ifs with h
  · rw [h, mul_comm]
  · simp
theorem up_comm (le : m ≤ n) (t : Fin n → (kv v)ˣ) (ht : ∀ i, i.val < m → t i = 1) (h : GLv v m) : dg t * up le h = up le h * dg t := by
  ext i k
  rw [Units.val_mul, Units.val_mul, val_diagonalUnit_eq_diagonal, mul_diagonal, diagonal_mul, up_apply]
  split_ifs with h1 h2
  · rw [ht _ h1.1, ht _ h1.2, mul_comm]
  · rw [h2, mul_comm]
  · simp
theorem diagonalUnit_mul_rows_eq_rows_mul (le : m ≤ n) (c : (kv v)ˣ) (x : Fin (n - m - 1) → Fin m → kv v) :
    dg (fun i => c ^ (i.val - m)) * rows le x = rows le (fun i => (c ^ i.val).val • x i) * dg fun i => c ^ (i.val - m) := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  rw [Units.val_mul, Units.val_mul, val_diagonalUnit_eq_diagonal, mul_diagonal, diagonal_mul]
  have e : ∀ y, (rows le y : GLv v n).val i k = block n 1 y i k := fun _ => rfl
  rw [e, e]
  unfold block
  split_ifs with h1 h2 h3 h4
  · rw [Nat.sub_eq_zero_of_le h1.le, Nat.sub_eq_zero_of_le h2.le, mul_comm]
  · rw [Nat.sub_eq_zero_of_le h1.le]; simp
  · simp
  · rw [h4, mul_comm]
  · simp
theorem lastRow_diagonalUnit_mul (t : Fin (m + 1) → (kv v)ˣ) (h : GLv v (m + 1)) : lastRow₄ (dg t * h) = (t (Fin.last m)).val • lastRow₄ h := by
  ext i; rw [lastRow_succ, lastRow_succ, Units.val_mul, val_diagonalUnit_eq_diagonal, diagonal_mul]; rfl

theorem zeta_coset [AdeleTopologyProperties K] (hC : L.Cells) (he : ‖e.val‖ < 1) (m : ℕ) : ∃ r > (0 : ℝ), ∀ (n : ℕ) (A : GLv v m → ℂ) (t : Fin m → (kv v)ˣ) (j : Fin m → ℤ) (b : ℂ), ∀ o ∈ KO v m, (∀ i, ‖(t i).val‖ = q v ^ (-j i)) →
    (∀ h, A (dg t * h) = b * (coset e o).indicator 1 h) → ∀ s, zeta L.μ L.ϖ n A s = (q v : ℂ) ^ twoRhoPairing j * b * r * qs v (s - (n - m) / 2) ^ ∑ i, j i := by
  obtain ⟨r, r0, hr⟩ := (hC m).2 e he
  refine ⟨r, r0, fun n A t j b o ho ht hA s => ?_⟩
  have h1 : (dg fun i => L.ϖ ^ (0 : Fin m → ℤ) i) = 1 := by ext i k; simp [val_diagonalUnit_eq_diagonal]
  have h2 : ∀ l, cell L.μ L.ϖ A (j + l) = (q v : ℂ) ^ twoRhoPairing j * (b * if l = 0 then r else 0) := fun l => by
    have := hr 0 l o ho
    rw [h1, one_mul] at this
    rw [cell_left L A t j ht, funext hA, cell_smul, this]
    split_ifs <;> simp [twoRhoPairing]
  rw [zeta, tsum_eq_single j fun l hl => ?_, cell_power']
  · have := h2 0
    rw [add_zero] at this
    rw [this]; simp [mul_assoc]
  · have := h2 (l - j)
    rw [add_sub_cancel] at this
    rw [cell_power', this]; simp [sub_eq_zero, hl]

theorem sum_id (m : ℕ) : 2 * ∑ i : Fin m, (i.val : ℤ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; linear_combination ih
theorem twoRho_shift_invariant (J a b : ℤ) : twoRhoPairing (fun i : Fin m => -(J * (a - i.val))) = twoRhoPairing fun i : Fin m => -(J * (b - i.val)) := by
  rw [twoRhoPairing, twoRhoPairing, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have : ∀ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * -(J * (a - i.val)) - (m - 1 - 2 * i.val) * -(J * (b - i.val)) = J * (b - a) * (m - 1) - J * (b - a) * 2 * i.val := fun i => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination -J * (b - a) * sum_id m
theorem sum_shift (J a : ℤ) : (((∑ i : Fin m, -(J * (a - i.val)) : ℤ)) : ℂ) = -(J * (a * m - m * (m - 1) / 2)) := by
  have : (2 : ℂ) * ∑ i : Fin m, (i.val : ℂ) = m * (m - 1) := by exact_mod_cast sum_id m
  push_cast
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (J / 2 : ℂ) * this
theorem powers (le : m ≤ n) {J : ℤ} (hJ : ‖c.val‖ = q v ^ J) (s : ℂ) :
    (∏ i : Fin (n - m - 1), ‖(c ^ i.val).val‖⁻¹ ^ m : ℝ) / (√‖c.val‖ : ℂ) ^ (m * ((n : ℤ) - m - 1).natAbs) * qs v (1 - s - (n - m) / 2) ^ (∑ i : Fin m, -(J * (m - i.val))) =
      (‖c.val‖ : ℂ) ^ ((n * m : ℕ) * (1 / 2 - s)) * qs v (s - (n - m) / 2) ^ ∑ i : Fin m, -(J * (n - 1 - i.val)) := by
  have q0 : 0 < q v := one_pos.trans one_lt_q
  obtain ⟨y, hy⟩ : ∃ y : ℝ, q v = Real.exp y := ⟨_, (Real.exp_log q0).symm⟩
  have h1 : ‖c.val‖ = Real.exp (J * y) := by rw [hJ, hy, ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
  have cp : ∀ (x : ℝ) (z : ℂ), (Real.exp x : ℂ) ^ z = exp (x * z) := fun x z => by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero x)), ← ofReal_log (Real.exp_pos x).le, Real.log_exp]
  have h2 : ((((n : ℤ) - m - 1).natAbs : ℕ) : ℂ) + 2 * ∑ i : Fin (n - m - 1), (i.val : ℂ) = (n - m - 1) ^ 2 := by
    have : ((((n : ℤ) - m - 1).natAbs : ℕ) : ℤ) + 2 * ∑ i : Fin (n - m - 1), (i.val : ℤ) = (n - m - 1) ^ 2 := by
      rw [sum_id]
      rcases le.eq_or_lt with rfl | lt
      · simp
      · rw [show ((n - m - 1 : ℕ) : ℤ) = n - m - 1 by omega, show ((((n : ℤ) - m - 1).natAbs : ℕ) : ℤ) = n - m - 1 by omega]; ring
    have := congrArg (Int.cast : ℤ → ℂ) this
    generalize ((n : ℤ) - m - 1).natAbs = N at this ⊢
    push_cast at this
    exact this
  simp only [Units.val_pow_eq_pow_val, norm_pow, qs, h1, hy, cp]
  simp only [← Real.exp_half, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_sum, ofReal_exp, ← exp_nat_mul, ← exp_int_mul, ← exp_sub, ← exp_add, sum_shift]
  congr 1
  generalize ((n : ℤ) - m - 1).natAbs = N at h2
  push_cast
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination (-(m * J * y) / 2 : ℂ) * h2

end Stable
end GeneralLinearForms.Pairs
