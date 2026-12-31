import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.LowerBlockContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.BlockEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBlockReversal
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ParameterTestIntegral GeneralLinearForms.Proofs₂.LongWeylElement
variable {𝕜 : Type} [RCLike 𝕜] {N r : ℕ}

theorem transpose_inv_cyclic_shift (n : ℕ) : transposeInverse₃ (sg n : GL (Fin n) 𝕜) = sg n := by
  apply Units.ext
  show ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (Equiv.refl _) (finRotate n))ᵀ = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix (finRotate n) (Equiv.refl _)
  rw [transpose_submatrix, transpose_one]

theorem transpose_inv_one (n : ℕ) : transposeInverse₃ (1 : GL (Fin n) 𝕜) = 1 := by
  apply Units.ext; show ((1 : GL (Fin n) 𝕜).inv)ᵀ = 1; simp

theorem transposeInv_pow (n : ℕ) (g : GL (Fin n) 𝕜) (j : ℕ) : transposeInverse₃ (g ^ j) = transposeInverse₃ g ^ j := by
  induction j with
  | zero => simp [transpose_inv_one]
  | succ j ih => rw [pow_succ, pow_succ, invTranspose_mul₁₁, ih]

theorem rot_val (b : Fin (N + 1)) (j : ℕ) : (((finRotate (N + 1)) ^ j) b).val = (b.val + j) % (N + 1) := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt b.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_succ_apply, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, add_assoc]

theorem cyclic_shift_pow_apply (j : ℕ) (b c : Fin (N + 1)) : ((sg (N + 1) : GL (Fin (N + 1)) 𝕜) ^ j).val b c = if ((finRotate (N + 1)) ^ j) b = c then 1 else 0 := by
  induction j generalizing b c with
  | zero => simp [one_apply]
  | succ j ih =>
    rw [pow_succ, Units.val_mul, mul_apply, Finset.sum_eq_single (((finRotate (N + 1)) ^ j) b)]
    · rw [ih, if_pos rfl, one_mul, pow_succ', Equiv.Perm.mul_apply]
      show (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (finRotate (N + 1) _) c = _
      rw [one_apply]
    · intro d _ hd
      rw [ih, if_neg (Ne.symm hd), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

def rv (N r a : ℕ) : ℕ := if a < r then r - 1 - a else N + r - a

theorem P_val (h : r ≤ N) (a c : Fin (N + 1)) : ((wl (N + 1) : GL (Fin (N + 1)) 𝕜) * sg (N + 1) ^ r).val a c = if c.val = rv N r a.val then 1 else 0 := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · have e1 : (wl (N + 1) : GL (Fin (N + 1)) 𝕜).val a (Fin.rev a) = 1 := by
      show (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (Fin.revPerm a) (Fin.rev a) = 1
      rw [one_apply, if_pos (Fin.revPerm_apply a)]
    rw [e1, one_mul, cyclic_shift_pow_apply]
    have e2 : (((finRotate (N + 1)) ^ r) (Fin.rev a)).val = rv N r a.val := by
      rw [rot_val, Fin.val_rev]
      have ha := a.isLt
      unfold rv
      split_ifs with h1
      · rw [show N + 1 - (a.val + 1) + r = (r - 1 - a.val) + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show N + 1 - (a.val + 1) + r = N + r - a.val by omega, Nat.mod_eq_of_lt (by omega)]
    by_cases hc : c.val = rv N r a.val
    · rw [if_pos hc, if_pos (Fin.ext (by rw [e2, hc]))]
    · rw [if_neg hc, if_neg (fun e => hc (by rw [← e, e2]))]
  · intro d _ hd
    have : (wl (N + 1) : GL (Fin (N + 1)) 𝕜).val a d = 0 := by
      show (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (Fin.revPerm a) d = 0
      rw [one_apply, if_neg]; exact fun e => hd e.symm
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem block_reversal_lt (h : r ≤ N) (a : ℕ) (ha : a < N + 1) : rv N r a < N + 1 := by unfold rv; split_ifs <;> omega
theorem block_reversal_symm (h : r ≤ N) (a b : ℕ) (ha : a < N + 1) (hb : b < N + 1) : b = rv N r a ↔ a = rv N r b := by
  unfold rv; split_ifs <;> omega

def hM (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : Mx (N + 1) 𝕜 := fun a b =>
  if ha : a.val < r then (if hb : b.val < r then x.val ⟨a, ha⟩ ⟨b, hb⟩ else if hc : r < b.val then Y ⟨a, ha⟩ ⟨b.val - r - 1, by omega⟩ else 0)
  else if a = b then 1 else 0

theorem hY_eq_gm_hM (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : (hY x Y : GL (Fin (N + 1)) 𝕜) = gm (hM x Y) := rfl

theorem ent (h : r ≤ N) (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) (a b : Fin (N + 1)) (i j : ℕ) (hi : i = rv N r a.val) (hj : j = rv N r b.val)
    (hi' : i < N + 1) (hj' : j < N + 1) :
    hM x Y ⟨i, hi'⟩ b = if e : j < N ∧ a.val < N then lowerBlockMatrixInv x Y ⟨j, e.1⟩ ⟨a.val, e.2⟩ else if (⟨j, hj'⟩ : Fin (N + 1)) = a then 1 else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  unfold rv at hi hj
  unfold hM lowerBlockMatrixInv
  simp only [Fin.ext_iff]
  split_ifs at hi hj ⊢ <;>
    first
    | rfl
    | (exfalso; omega)
    | (refine congrArg₂ _ (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega)

theorem key (h : r ≤ N) (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) :
    ((wl (N + 1) : GL (Fin (N + 1)) 𝕜) * sg (N + 1) ^ r).val * of (hM x Y) = (transposeInverse₃ (up N.le_succ (lowerBlockUnit h x Y))).val * ((wl (N + 1) : GL (Fin (N + 1)) 𝕜) * sg (N + 1) ^ r).val := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  rw [mul_apply, mul_apply, Finset.sum_eq_single (⟨rv N r a.val, block_reversal_lt h _ ha⟩ : Fin (N + 1)), Finset.sum_eq_single (⟨rv N r b.val, block_reversal_lt h _ hb⟩ : Fin (N + 1))]
  · rw [P_val h, if_pos rfl, one_mul, P_val h, if_pos ((block_reversal_symm h _ _ (block_reversal_lt h _ hb) hb).2 rfl), mul_one]
    show hM x Y ⟨rv N r a.val, _⟩ b = ((up N.le_succ (lowerBlockUnit h x Y)).inv)ᵀ a ⟨rv N r b.val, _⟩
    rw [transpose_apply]
    have e : (up N.le_succ (lowerBlockUnit h x Y)).inv = (up N.le_succ (lowerBlockUnit h x Y)⁻¹).val := by rw [map_inv]; rfl
    rw [e, GeneralLinearForms.Proofs₂.MatrixBlockEmbedding.up_entry]
    exact ent h x Y a b _ _ rfl rfl _ _
  · intro c _ hc
    rw [P_val h, if_neg, mul_zero]
    intro e
    exact hc (Fin.ext ((block_reversal_symm h _ _ c.isLt hb).1 e))
  · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro c _ hc
    rw [P_val h, if_neg (fun e => hc (Fin.ext e)), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem main : InverseTransposeBlockMatrixIdentity := by
  intro 𝕜 _ N r h x Y
  set P : GL (Fin (N + 1)) 𝕜 := wl (N + 1) * sg (N + 1) ^ r with hP
  set U : GL (Fin (N + 1)) 𝕜 := up N.le_succ (lowerBlockUnit h x Y) with hU
  have tP : transposeInverse₃ P = P := by rw [hP, invTranspose_mul₁₁, tinv_wl_eq_wl, transposeInv_pow, transpose_inv_cyclic_shift]
  have hk := key h x Y
  have hval : (P⁻¹ * transposeInverse₃ U * P).val = of (hM x Y) := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← hk, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hh : (hY x Y : GL (Fin (N + 1)) 𝕜) = P⁻¹ * transposeInverse₃ U * P := by
    have hu : IsUnit (of (hM x Y) : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) := ⟨P⁻¹ * transposeInverse₃ U * P, hval⟩
    rw [hY_eq_gm_hM]; unfold gm; rw [dif_pos hu]
    exact Units.ext (hu.unit_spec.trans hval.symm)
  have tPi : transposeInverse₃ P⁻¹ = P⁻¹ := by
    have : transposeInverse₃ P⁻¹ * transposeInverse₃ P = 1 := by rw [← invTranspose_mul₁₁, inv_mul_cancel, transpose_inv_one]
    rw [tP] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [lw_eq_lowerBlockUnit h, hh, invTranspose_mul₁₁, transposeInv_pow, transpose_inv_cyclic_shift, invTranspose_mul₁₁, invTranspose_mul₁₁, tPi, invTranspose_invTranspose₉, tP, ← mul_assoc, ← hP]
  group
  rfl

end GeneralLinearForms.Proofs₂.RankinSelbergBlockReversal
