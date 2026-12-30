import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

section alg
variable {R : Type} [CommRing R] {m : ℕ}

abbrev U (y : GL (Fin m) R) : GL (Fin (m + 1)) R := up m.le_succ y

theorem up_cc (a : GL (Fin m) R) (i j : Fin m) : (U a).val i.castSucc j.castSucc = a.val i j := by
  rw [ColumnsBlocksConjugation.up_apply, dif_pos ⟨i.2, j.2⟩]; rfl
theorem up_cl (a : GL (Fin m) R) (i : Fin m) : (U a).val i.castSucc (Fin.last m) = 0 := by
  rw [ColumnsBlocksConjugation.up_apply, dif_neg (by simp), if_neg (Fin.castSucc_lt_last i).ne]
theorem up_lc (a : GL (Fin m) R) (j : Fin m) : (U a).val (Fin.last m) j.castSucc = 0 := by
  rw [ColumnsBlocksConjugation.up_apply, dif_neg (by simp), if_neg (Fin.castSucc_lt_last j).ne']
theorem blockEmbed_last_last₂ (a : GL (Fin m) R) : (U a).val (Fin.last m) (Fin.last m) = 1 := by
  rw [ColumnsBlocksConjugation.up_apply, dif_neg (by simp), if_pos rfl]

theorem one_cc (i j : Fin m) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc j.castSucc =
    (1 : Matrix (Fin m) (Fin m) R) i j := by
  simp [Matrix.one_apply]
theorem one_cl (i : Fin m) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc (Fin.last m) = 0 :=
  Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne
theorem one_lc (i : Fin m) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) i.castSucc = 0 :=
  Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne'

variable (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (y : GL (Fin m) R)

theorem mul_blockEmbed_castSucc (i : Fin (m + 1)) (j : Fin m) :
    (N * (U y).val) i j.castSucc = ∑ r, N i r.castSucc * y.val r j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [up_cc, up_lc, mul_zero, add_zero]
theorem mul_blockEmbed_last (i : Fin (m + 1)) : (N * (U y).val) i (Fin.last m) = N i (Fin.last m) := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [up_cl, blockEmbed_last_last₂, mul_zero, mul_one, Finset.sum_const_zero, zero_add]
theorem blockEmbed_mul_apply_castSucc (i : Fin m) (j : Fin (m + 1)) :
    ((U y).val * N) i.castSucc j = ∑ l, y.val i l * N l.castSucc j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [up_cc, up_cl, zero_mul, add_zero]
theorem blockEmbed_mul_apply_last (j : Fin (m + 1)) : ((U y).val * N) (Fin.last m) j = N (Fin.last m) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp only [up_lc, blockEmbed_last_last₂, zero_mul, one_mul, Finset.sum_const_zero, zero_add]

theorem conj_cc (h11 : ∀ i j : Fin m, N i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) R) i j) (i j : Fin m) :
    ((U y⁻¹).val * N * (U y).val) i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) R) i j := by
  simp only [mul_blockEmbed_castSucc, blockEmbed_mul_apply_castSucc, h11]
  have : ∀ r, ∑ l, (y⁻¹).val i l * (1 : Matrix (Fin m) (Fin m) R) l r = (y⁻¹).val i r := fun r => by
    rw [← Matrix.mul_apply, Matrix.mul_one]
  simp only [this]
  rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem conj_cl (i : Fin m) : ((U y⁻¹).val * N * (U y).val) i.castSucc (Fin.last m) =
    ∑ l, (y⁻¹).val i l * N l.castSucc (Fin.last m) := by
  rw [mul_blockEmbed_last, blockEmbed_mul_apply_castSucc]
theorem conj_lc (j : Fin m) : ((U y⁻¹).val * N * (U y).val) (Fin.last m) j.castSucc =
    ∑ r, N (Fin.last m) r.castSucc * y.val r j := by
  simp only [mul_blockEmbed_castSucc, blockEmbed_mul_apply_last]
theorem conj_blockEmbed_last_last : ((U y⁻¹).val * N * (U y).val) (Fin.last m) (Fin.last m) = N (Fin.last m) (Fin.last m) := by
  rw [mul_blockEmbed_last, blockEmbed_mul_apply_last]

abbrev sb (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  A.submatrix Fin.castSucc Fin.castSucc

theorem blk (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hAB : A * B = 1) (hBA : B * A = 1)
    (hz : ∀ j : Fin m, A (Fin.last m) j.castSucc = 0) :
    (∀ j : Fin m, B (Fin.last m) j.castSucc = 0) ∧ sb A * sb B = 1 ∧ sb B * sb A = 1 := by
  have hd : A (Fin.last m) (Fin.last m) * B (Fin.last m) (Fin.last m) = 1 := by
    have := congrFun (congrFun hAB (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at this
    simpa [hz] using this
  have hc : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0 := fun j => by
    have := congrFun (congrFun hAB (Fin.last m)) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, one_lc] at this
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_add] at this
    calc B (Fin.last m) j.castSucc
        = B (Fin.last m) (Fin.last m) * (A (Fin.last m) (Fin.last m) * B (Fin.last m) j.castSucc) := by
          rw [← mul_assoc, mul_comm (B _ _), hd, one_mul]
      _ = 0 := by rw [this, mul_zero]
  refine ⟨hc, ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hAB i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, one_cc, hc, mul_zero, add_zero] at this
    rw [Matrix.mul_apply, ← this]; rfl
  · ext i j
    have := congrFun (congrFun hBA i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, one_cc, hz, mul_zero, add_zero] at this
    rw [Matrix.mul_apply, ← this]; rfl

theorem blk' (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hAB : A * B = 1) (hBA : B * A = 1)
    (hz : ∀ j : Fin m, A j.castSucc (Fin.last m) = 0) :
    (∀ j : Fin m, B j.castSucc (Fin.last m) = 0) ∧ sb A * sb B = 1 ∧ sb B * sb A = 1 := by
  obtain ⟨h1, h2, h3⟩ := blk Aᵀ Bᵀ (by rw [← transpose_mul, hBA, transpose_one])
    (by rw [← transpose_mul, hAB, transpose_one]) hz
  refine ⟨h1, ?_, ?_⟩
  · have := congrArg transpose h3
    rwa [transpose_mul, transpose_one] at this
  · have := congrArg transpose h2
    rwa [transpose_mul, transpose_one] at this

end alg

end GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
