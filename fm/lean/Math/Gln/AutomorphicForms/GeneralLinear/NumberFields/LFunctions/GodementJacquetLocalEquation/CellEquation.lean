import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ZetaIntegralProducts

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal ENNReal TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.StepLc
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place extendByZero_val)
open WeightedShifting (mx)

open WeightedShifting.TestFunctionsFourierInversion (ballTruncatedMatrixCharacter)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} (L : Place v) (h : m + m' = n)

def rect (a : (kv v)ˣ) (b : Fin m → Fin m' → kv v) (c : Fin m' → Fin m → kv v) (x : Fin m → Fin m' → kv v) : ℂ := if ‖x - b‖ ≤ ‖a.val‖ then L.ψ (of x * of c).trace else 0
theorem norm_blockMatrix (A B C D A' B' C' D') {r : ℝ} (r0 : 0 ≤ r) : ‖of.symm (blockMatrix₂ (v := v) h A B C D) - of.symm (blockMatrix₂ h A' B' C' D')‖ ≤ r ↔
    (‖of.symm A - of.symm A'‖ ≤ r ∧ ‖of.symm B - of.symm B'‖ ≤ r) ∧ ‖of.symm C - of.symm C'‖ ≤ r ∧ ‖of.symm D - of.symm D'‖ ≤ r := by
  simp [pi_norm_le_iff_of_nonneg r0, forall_lo_hi h, forall_and, and_and_and_comm]
theorem trace_blockMatrix (A B C D) : (blockMatrix₂ (v := v) h A B C D).trace = A.trace + D.trace := by simp [trace, sum_lo_hi h]
theorem blockMatrix_zero : of.symm (blockMatrix₂ (v := v) h 0 0 0 0) = 0 := by simp [blockMatrix₂]
theorem mem_grp {e : Level v} {g : GLv v n} : g ∈ e.grp n ↔ ‖mx g - WeightedShifting.one‖ ≤ ‖e.1‖ := Level.mem_grp.trans (WeightedShifting.norm_le_iff (x := mx g - WeightedShifting.one) (norm_nonneg _)).symm
theorem cell_mem {e : Level v} {a x b z} (H : bt h a x b * lw h (of z) ∈ e.grp n) : ‖z‖ ≤ ‖e.1‖ := by
  rw [mem_grp, mx, right_val, WeightedShifting.one, ← blockMatrix_one₂ h, norm_blockMatrix _ _ _ _ _ _ _ _ _ (norm_nonneg _)] at H
  have := Deligne.StandardInductionStep.norm_mul_le' (mx b⁻¹) (of.symm (b.val * of z))
  have o : ‖mx b⁻¹‖ ≤ 1 := (WeightedShifting.norm_le_iff zero_le_one).2 fun i k => (Pairs.mem_integralGL_iff_norm_inv_le_one.1 (Level.mem_maximalCompact₃ (mem_grp.2 H.2.2)) i k).2
  refine le_trans (by simpa using this) ((mul_le_of_le_one_left (norm_nonneg _) o).trans ?_)
  exact (congrArg _ (sub_zero _).symm).trans_le H.2.1
theorem lw_mem_grp_of_norm_le {e : Level v} {z} (H : ‖z‖ ≤ ‖e.1‖) : lw h (of z) ∈ e.grp n := by
  rw [mem_grp, mx, lowerUnipotentBlock_val, WeightedShifting.one, ← blockMatrix_one₂ h, norm_blockMatrix _ _ _ _ _ _ _ _ _ (norm_nonneg _)]
  simpa using (congrArg _ (sub_zero z)).trans_le H

variable [AdeleTopologyProperties K]
theorem integrable_rect (a : (kv v)ˣ) (b : Fin m → Fin m' → kv v) (c) : Integrable (rect L a b c) (muM L.μ m m') := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L m m'
  have t : Continuous fun x : Fin m → Fin m' → kv v => L.ψ (of x * of c).trace :=
    L.self.continuous.comp (Continuous.matrix_trace (Continuous.matrix_mul (A := fun x : Fin m → Fin m' → kv v => of x) continuous_id continuous_const))
  refine ((t.continuousOn.integrableOn_compact (isCompact_closedBall b ‖a.val‖)).integrable_indicator measurableSet_closedBall).congr (.of_forall fun x => ?_)
  simp [rect, Set.indicator, dist_eq_norm]
theorem integral_rect (a : (kv v)ˣ) (b : Fin m → Fin m' → kv v) (c) : ∫ x, rect L a b c x ∂muM L.μ m m' = (((‖a.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ m') ^ m * rect L (L.δ / a) 0 b c := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := L.self.haar
  have := L.self.haarVec m'
  have tr (x : Fin m → Fin m' → kv v) : L.ψ (of x * of c).trace = ∏ i, ∏ k, L.ψ (x i k * c k i) := by
    simp only [← WeightedShifting.TestFunctionsFourierInversion.map_sum]; rfl
  have e (x : Fin m → Fin m' → kv v) : rect L a b c x = ∏ i, ∏ k, if ‖x i k - b i k‖ ≤ ‖a.val‖ then L.ψ (x i k * c k i) else 0 := by
    simp only [rect, tr, Fintype.prod_ite_zero, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    convert Fintype.prod_ite_zero.symm <;> first | rfl | exact Classical.decPred _
  have e1 (i : Fin m) : ∫ r, ∏ k, (if ‖r k - b i k‖ ≤ ‖a.val‖ then L.ψ (r k * c k i) else 0) ∂(Measure.pi fun _ => L.μ) = _ :=
    integral_fintype_prod_eq_prod (fun k (z : kv v) => if ‖z - b i k‖ ≤ ‖a.val‖ then L.ψ (z * c k i) else 0)
  simp only [e]
  rw [muM, integral_fintype_prod_eq_prod fun i (r : Fin m' → kv v) => ∏ k, if ‖r k - b i k‖ ≤ ‖a.val‖ then L.ψ (r k * c k i) else 0]
  simp only [e1, WeightedShifting.TestFunctionsFourierInversion.ball' L.self]
  rw [rect, trace_mul_comm, tr, mul_ite, mul_zero]
  simp only [Fintype.prod_ite_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine if_congr ?_ rfl rfl
  rw [sub_zero, forall_comm]
  simp only [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  simp only [Units.val_div_eq_div_val, norm_div, norm_mul, le_div_iff₀' (norm_pos_iff.2 a.ne_zero)]
theorem fourier_wave_eq_mul_wave (a : (kv v)ˣ) (b y : Mx n (kv v)) : fourier L.μ L.ψ (ballTruncatedMatrixCharacter L.ψ a b 0) y = (((‖a.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ n) ^ n * ballTruncatedMatrixCharacter L.ψ (L.δ / a) 0 b y := by
  have := (s_GodementJacquet_St_lcF K v).1
  exact (WeightedShifting.TestFunctionsFourierInversion.transform_truncatedCharacter L.self a b 0 y).trans (by rw [zero_add])
theorem fourier_fixed {Φ : Mx n (kv v) → ℂ} {g g' : GLv v n} (d : ‖(g * g').val.det‖ = 1) (H : ∀ x, Φ (both g g' x) = Φ x) (y) : fourier L.μ L.ψ Φ (both g'⁻¹ g⁻¹ y) = fourier L.μ L.ψ Φ y := by
  have := congrFun (fourier_move (L := L) (Φ := Φ) g g') y
  simpa only [H, d, Real.log_one, ofReal_zero, mul_zero, exp_zero, one_smul] using this.symm

variable {L} in
theorem good_cell {β₁ β₁' P₁ β₂ β₂' P₂} {r : (kv v)ˣ} {w : Mx n (kv v)} (e : Level v) (fix : ∀ κ ∈ e.grp n, ∀ x, ballTruncatedMatrixCharacter L.ψ r w 0 (both 1 κ x) = ballTruncatedMatrixCharacter L.ψ r w 0 x)
    {c₁ c₂} (h₁ : ∀ A : Mx m (kv v), Good L β₁ β₁' (ballTruncatedMatrixCharacter L.ψ r A 0) c₁ P₁) (h₂ : ∀ D : Mx m' (kv v), Good L β₂ β₂' (ballTruncatedMatrixCharacter L.ψ r D 0) c₂ P₂) {c : GLv v n → ℂ}
    (hc : ∀ a x b z, c (bt h a x b * lw h (of z)) = if ‖z‖ ≤ ‖e.1‖ then (√(‖a.val.det‖ ^ m' / ‖b.val.det‖ ^ m) : ℝ) * (c₁ a * c₂ b) else 0) :
    Good L (β₁ + β₂) (β₁' + β₂') (ballTruncatedMatrixCharacter L.ψ r w 0) c (P₁ * P₂) := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, w = of.symm (blockMatrix₂ h (of A) (of B) (of C) (of D)) := ⟨_, _, _, _, eq_blockMatrix h (of w)⟩
  obtain ⟨F, F', a, a', f⟩ := h₁ A
  obtain ⟨G, G', b, b', g⟩ := h₂ D
  have iZ := integrable_rect L (m := m') (m' := m) (Units.mk0 e.1 e.2.1) 0 0
  refine ⟨_, _, zeta_right h a b ((integrable_rect L r B 0).const_mul (if ‖C‖ ≤ ‖r.val‖ then 1 else 0)) iZ fun a x b z => ?_,
    zeta_left h a' b' ((integrable_rect L (L.δ / r) 0 C).const_mul ((((‖r.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ (m * m')) ^ 2)) iZ fun a x b z => ?_, fun s => ?_⟩
  · rw [hc]
    split_ifs with hz hC hC
    all_goals try (simp [rect, hz]; done)
    all_goals
      rw [show mx (bt h a (of x) b * lw h (of z)) = both 1 (lw h (of z)) (mx (bt h a (of x) b)) by simp [both, WeightedShifting.toMatrix_mul_eq_mul, WeightedShifting.toMatrix_one_eq_one], fix _ (lw_mem_grp_of_norm_le h hz)]
      simp only [ballTruncatedMatrixCharacter, rect, mx, blockTriangular_val, norm_blockMatrix _ _ _ _ _ _ _ _ _ (norm_nonneg _), Equiv.symm_apply_apply, show ‖of.symm (0 : Matrix _ _ _) - C‖ = ‖C‖ from (congrArg _ (zero_sub C)).trans (norm_neg C)]
      simp [hz, hC, ite_and]
    split_ifs <;> ring
  · obtain ⟨x', hx⟩ := blocks_iff_exists_blockTriangular.1 (blocks_blockTriangular h a (of x) b).inv
    rw [_root_.mul_inv_rev, hx, lowerUnipotentBlock_inv₂, show -of z = of (-z) from rfl, hc, norm_neg]
    split_ifs with hz
    swap
    · simp [rect, hz]
    have k := Level.inv_mem (lw_mem_grp_of_norm_le h hz)
    rw [show mx (lw h (of z) * bt h a (of x) b) = both (lw h (of z))⁻¹⁻¹ 1⁻¹ (mx (bt h a (of x) b)) by simp [both, WeightedShifting.toMatrix_mul_eq_mul, WeightedShifting.toMatrix_one_eq_one], fourier_fixed L (by rw [one_mul, Level.norm_det k]) (fix _ k),
      show ‖a⁻¹.val.det‖ ^ m' / ‖b⁻¹.val.det‖ ^ m = ‖b.val.det‖ ^ m / ‖a.val.det‖ ^ m' by simp [div_eq_mul_inv, mul_comm]]
    simp only [fourier_wave_eq_mul_wave]
    rw [ballTruncatedMatrixCharacter, ← blockMatrix_zero h]
    simp only [ballTruncatedMatrixCharacter, rect, mx, blockTriangular_val, norm_blockMatrix _ _ _ _ _ _ _ _ _ (norm_nonneg _), Equiv.symm_apply_apply, Equiv.apply_symm_apply, blockMatrix_mul₂, trace_blockMatrix, trace_add, AddChar.map_add_eq_mul,
      show ∀ i j, of.symm (0 : Matrix (Fin i) (Fin j) (kv v)) = 0 from fun _ _ => rfl, sub_zero, Units.val_mk0, hz, norm_zero, norm_nonneg, true_and, ite_and, ← h, Matrix.zero_mul, of_zero,
      Matrix.mul_zero, trace_zero, AddChar.map_zero_eq_one]
    split_ifs <;> ring
  · have := congrArg (fun x : ℝ => (x : ℂ) ^ (m * m')) (Deligne.volume_dual L r)
    simp only [ofReal_mul, mul_pow, ofReal_one, one_pow] at this
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, f, g, integral_const_mul, integral_rect L r, integral_rect L (L.δ / r), div_div_cancel]
    simp only [rect, sub_zero, norm_zero, norm_nonneg, of_zero, Matrix.mul_zero, Matrix.zero_mul, trace_zero, AddChar.map_zero_eq_one, ← pow_mul, mul_comm m' m, ite_true]
    rw [pow_mul _ (m * m') 2, sq, mul_assoc (_ ^ (m * m')), ← mul_assoc _ (_ ^ (m * m')) (ite _ _ _), this]
    ring

end GeneralLinearForms.LocalBijection.StepLc
