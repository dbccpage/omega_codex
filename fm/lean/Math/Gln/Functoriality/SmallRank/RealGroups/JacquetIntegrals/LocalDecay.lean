import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HadamardInequality
import Gln.ForMathlib.Compatibility.MemLp
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.Operator NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def hL (g : G 𝕜 n) : ℝ := 1 + ‖g.val‖ + ‖(g⁻¹).val‖
theorem one_le_hL₂ (g : G 𝕜 n) : 1 ≤ hL g := by
  have := norm_nonneg g.val
  have := norm_nonneg (g⁻¹).val
  unfold hL; linarith
theorem localHeight_inv (g : G 𝕜 n) : hL g⁻¹ = hL g := by
  simp only [hL, inv_inv]; ring
theorem row_sum_le (x : Matrix (Fin n) (Fin n) 𝕜) (a) : ∑ c, ‖x a c‖ ≤ ‖x‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : ∑ j, ‖x a j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖x i j‖₊ := Finset.le_sup (f := fun i => ∑ j, ‖x i j‖₊) (Finset.mem_univ a)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 h
theorem ent_le_norm (x : Matrix (Fin n) (Fin n) 𝕜) (a b) : ‖x a b‖ ≤ ‖x‖ :=
  (Finset.single_le_sum (f := fun c => ‖x a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans (row_sum_le x a)
theorem iwasawaDiagonal_le_norm (g : G 𝕜 n) (a) : dI g a ≤ ‖g.val‖ := by
  have h1 := dI_sq_le_sum_norm_sq g a
  set S := ∑ c, ‖g.val a c‖ with hS
  have h2 : ∑ c, ‖g.val a c‖ ^ 2 ≤ S ^ 2 := by
    have e : S ^ 2 = ∑ c, ‖g.val a c‖ * S := by rw [sq, ← Finset.sum_mul]
    rw [e]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun c => ‖g.val a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c))
      (norm_nonneg _)
  have h3 : dI g a ≤ S := abs_le_of_sq_le_sq' (h1.trans h2) (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.2
  exact h3.trans (row_sum_le _ a)
theorem K_norm {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : ‖k.val‖ ≤ n := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖k.val i j‖₊) ≤ (n : ℝ≥0) := Finset.sup_le fun a _ => by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖k.val a j‖₊ ≤ 1 := fun j _ => by
      have := Finset.single_le_sum (f := fun c => ‖k.val a c‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
      simp only [K_row hk a] at this
      have := (sq_le_one_iff₀ (norm_nonneg _)).1 this
      exact_mod_cast this
    simpa using Finset.sum_le_card_nsmul _ _ _ h1
  exact_mod_cast this
def Qb (y : G 𝕜 n) : ℝ := (1 + n) * hL y
def Bd (y : G 𝕜 n) : ℝ := Qb y ^ n
theorem one_le_Qb (y : G 𝕜 n) : 1 ≤ Qb y := by
  have h := one_le_hL₂ y
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Qb; nlinarith
theorem Bd_ge (y : G 𝕜 n) : 1 ≤ Bd y := one_le_pow₀ (one_le_Qb y)
theorem Bd_inv (y : G 𝕜 n) : Bd y⁻¹ = Bd y := by simp only [Bd, Qb, localHeight_inv]
theorem dI_mul_le_Qb_of_mem_KK {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (y : G 𝕜 n) (a) : dI (k * y) a ≤ Qb y := by
  have h1 := iwasawaDiagonal_le_norm (k * y) a
  have h2 : ‖(k * y).val‖ ≤ ‖k.val‖ * ‖y.val‖ := by rw [Units.val_mul]; exact norm_mul_le _ _
  have h3 : ‖k.val‖ * ‖y.val‖ ≤ n * ‖y.val‖ := mul_le_mul_of_nonneg_right (K_norm hk) (norm_nonneg _)
  have h4 : ‖y.val‖ ≤ hL y := by
    have := norm_nonneg (y⁻¹).val
    unfold hL; linarith
  have h5 := one_le_hL₂ y
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Qb
  nlinarith
theorem Dl_mul_le_Bd_of_mem_KK {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (y : G 𝕜 n) (i : ℕ) : RowExteriorNorm i (k * y) ≤ Bd y := by
  have h1 : RowExteriorNorm i (k * y) ≤ ∏ a : Fin n with i ≤ a.val, Qb y :=
    Finset.prod_le_prod₀ (fun a _ => (B.iwasawaDiag_pos _ a).le) fun a _ => dI_mul_le_Qb_of_mem_KK hk y a
  rw [Finset.prod_const] at h1
  refine h1.trans (pow_le_pow_right₀ (one_le_Qb y) ?_)
  exact (Finset.card_le_univ _).trans (by simp)
theorem Dl_mul_le_Dl_mul_Bd (x y : G 𝕜 n) (i : ℕ) : RowExteriorNorm i (x * y) ≤ RowExteriorNorm i x * Bd y := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ x
  have e1 : RowExteriorNorm i (b * k * y) = (∏ a : Fin n with i ≤ a.val, ‖b.val a a‖) * RowExteriorNorm i (k * y) := by
    rw [RowExteriorNorm, RowExteriorNorm, mul_assoc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => L.dI_blockTriangular_mul ext hb _ a
  have e2 : RowExteriorNorm i (b * k) = ∏ a : Fin n with i ≤ a.val, ‖b.val a a‖ := by
    rw [RowExteriorNorm]; exact Finset.prod_congr rfl fun a _ => B.dI_triangular_mul_compact hb hk a
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (Dl_mul_le_Bd_of_mem_KK hk y i) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
theorem Dl_le_Dl_mul_mul_Bd (x y : G 𝕜 n) (i : ℕ) : RowExteriorNorm i x ≤ RowExteriorNorm i (x * y) * Bd y := by
  have := Dl_mul_le_Dl_mul_Bd (x * y) y⁻¹ i
  rwa [mul_inv_cancel_right, Bd_inv] at this
theorem abel (T l : ℕ → ℝ) (k : ℕ) : ∑ a ∈ range (k + 1), T a * (l a - l (a + 1)) =
    T 0 * l 0 - ∑ a ∈ range k, (T a - T (a + 1)) * l (a + 1) - T k * l (k + 1) := by
  induction k with
  | zero => simp; ring
  | succ k ih => rw [sum_range_succ, ih, sum_range_succ (fun a => (T a - T (a + 1)) * l (a + 1))]; ring
theorem J_sq (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) : ‖J.val.det‖ = 1 := by
  have e : (J * J).val = 1 := by
    ext r c
    rw [J_mul J hJ, hJ, Matrix.one_apply]
    simp [eq_comm]
  have := congrArg Matrix.det e
  rw [Units.val_mul, det_mul, det_one] at this
  have h2 : ‖J.val.det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, this]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
theorem lowerRowsVolume_zero_antidiagonal_mul (J : G 𝕜 n) (hJ : ∀ r c, J.val r c = if c = r.rev then 1 else 0) (y : AboveDiagonalIndex₃ n → 𝕜) : RowExteriorNorm 0 (J * uG y) = 1 := by
  rw [minorBound_zero_eq_norm_det, Units.val_mul, det_mul, norm_mul, J_sq J hJ, unitriangularOf_val, det_one_add_strictUpper]; simp
end ArchimedeanWhittakerTheory.Jac
