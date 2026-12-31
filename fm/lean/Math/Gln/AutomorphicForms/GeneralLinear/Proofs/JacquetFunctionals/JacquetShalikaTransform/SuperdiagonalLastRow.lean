import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.CellTranslation

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma mul_upperBlock_apply_castSucc (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) (a : Fin (m + 1)) (b : Fin m) :
    (g * up (Nat.le_succ m) k).val a b.castSucc = ∑ c : Fin m, g.val a c.castSucc * k.val c b := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, up_lc, mul_zero, add_zero]
  simp only [up_cc]

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma mul_upperBlock_apply_last (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) (a : Fin (m + 1)) :
    (g * up (Nat.le_succ m) k).val a (Fin.last m) = g.val a (Fin.last m) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, upper_left_embedding_last_last, mul_one]
  simp only [up_cl, mul_zero, Finset.sum_const_zero, zero_add]

lemma Bk_mul_up (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) : LowerLeftBlock₅ (g * up (Nat.le_succ m) k).val = LowerLeftBlock₅ g.val * k.val := by
  ext a b
  rw [Matrix.mul_apply]
  exact mul_upperBlock_apply_castSucc g k a.succ b

lemma ck_mul_up (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) : ck (g * up (Nat.le_succ m) k).val = ck g.val := by
  funext a; exact mul_upperBlock_apply_last g k a.succ

lemma det_up (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) (h : (LowerLeftBlock₅ g.val).det ≠ 0) : (LowerLeftBlock₅ (g * up (Nat.le_succ m) k).val).det ≠ 0 := by
  rw [Bk_mul_up, Matrix.det_mul]; exact mul_ne_zero h (det_val_ne_zero₂ k)

lemma cellCoordinate_mul_upperBlock (g : GL (Fin (m + 1)) 𝕜) (k : GL (Fin m) 𝕜) : xk (g * up (Nat.le_succ m) k).val = k⁻¹.val.mulVec (xk g.val) := by
  unfold xk
  rw [Bk_mul_up, ck_mul_up, Matrix.mul_inv_rev, Matrix.coe_units_inv, Matrix.mulVec_mulVec]

theorem dlo_0s (h : GL (Fin m) 𝕜) (j : Fin m) : (dlo h).val 0 j.succ = 0 := by
  have := dlo_val h (Fin.last m) j.castSucc
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one, LastRowIntegrationFormula.up_lc] at this

lemma dlo_mul_s (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) (a : Fin m) (b : Fin (m + 1)) :
    (dlo k * g).val a.succ b = ∑ c : Fin m, k.val a c * g.val c.succ b := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, dlo_s0, zero_mul, zero_add]
  simp only [lowerBlock_apply_succ_succ]

lemma dlo_mul_0 (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) (b : Fin (m + 1)) : (dlo k * g).val 0 b = g.val 0 b := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, dlo_00, one_mul]
  simp only [dlo_0s, zero_mul, Finset.sum_const_zero, add_zero]

lemma Bk_dlo_mul (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) : LowerLeftBlock₅ (dlo k * g).val = k.val * LowerLeftBlock₅ g.val := by
  ext a b
  rw [Matrix.mul_apply]
  exact dlo_mul_s k g a b.castSucc

lemma ck_dlo_mul_eq_mulVec (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) : ck (dlo k * g).val = k.val.mulVec (ck g.val) := by
  funext a; exact dlo_mul_s k g a (Fin.last m)

lemma det_dlo (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) : (LowerLeftBlock₅ (dlo k * g).val).det ≠ 0 ↔ (LowerLeftBlock₅ g.val).det ≠ 0 := by
  rw [Bk_dlo_mul, Matrix.det_mul]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (det_val_ne_zero₂ k) h⟩

lemma xk_dlo_mul (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) : xk (dlo k * g).val = xk g.val := by
  unfold xk
  rw [Bk_dlo_mul, ck_dlo_mul_eq_mulVec, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_val_ne_zero₂ k)), Matrix.mul_one]

lemma ak_dlo_mul (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) : ak (dlo k * g).val = ak g.val := by
  unfold ak
  rw [xk_dlo_mul, dlo_mul_0]
  simp only [dlo_mul_0]

lemma uc_val_apply_castSucc (x : Fin m → 𝕜) (a : Fin (m + 1)) (b : Fin m) : (uc x).val a b.castSucc = (1 : MM 𝕜 m) a b.castSucc := by
  have := mul_uc1 1 x a b
  rwa [one_mul] at this

lemma uc_val_castSucc_last (x : Fin m → 𝕜) (a : Fin m) : (uc x).val a.castSucc (Fin.last m) = x a := by
  have := mul_columnUnipotent_apply_last 1 x a.castSucc
  rw [one_mul] at this
  rw [this]
  simp [Matrix.one_apply, Fin.castSucc_ne_last]

lemma uc_val_last_last (x : Fin m → 𝕜) : (uc x).val (Fin.last m) (Fin.last m) = 1 := by
  have := mul_columnUnipotent_apply_last 1 x (Fin.last m)
  rw [one_mul] at this
  rw [this]
  simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm]

open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula in
lemma upperBlock_mul_unipotentColumn (h : GL (Fin m) 𝕜) (y : Fin m → 𝕜) : up (Nat.le_succ m) h * uc y = uc (h.val.mulVec y) * up (Nat.le_succ m) h := by
  ext a b
  refine Fin.lastCases ?_ (fun j => ?_) b
  · rw [mul_columnUnipotent_apply_last, mul_upperBlock_apply_last]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [upper_left_embedding_last_last, uc_val_last_last]; simp [up_lc]
    · rw [up_cl, uc_val_castSucc_last]; simp [up_cc, Matrix.mulVec, dotProduct]
  · rw [mul_uc1, mul_upperBlock_apply_castSucc]
    simp only [uc_val_apply_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [up_lc]; simp [Matrix.one_apply, (Fin.castSucc_ne_last _).symm]
    · rw [up_cc]; simp [Matrix.one_apply]

lemma ident (k h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) :
    dlo k * (sg (m + 1))⁻¹ * uc (h.val.mulVec x) * (up (Nat.le_succ m) h * η) = dlo (k * h) * ((sg (m + 1))⁻¹ * uc x * η) := by
  have e : uc (h.val.mulVec x) * (up (Nat.le_succ m) h * η) = up (Nat.le_succ m) h * uc x * η := by
    rw [← mul_assoc, ← upperBlock_mul_unipotentColumn]
  rw [mul_assoc, e]
  unfold dlo
  rw [map_mul]
  group

lemma superdiagonalSum_unipotentColumn (z : Fin m → 𝕜) : sup 0 (uc z) = ∑ a : Fin m, if a.val + 1 = m then z a else 0 := by
  unfold sup
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ b : Fin (m + 1), ¬ (0 ≤ (Fin.last m).val ∧ (Fin.last m).val + 1 = b.val) := fun b hb => by
    have := b.2; simp at hb; omega
  simp only [h1, if_false, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_castSucc]
  have h2 : ∀ b : Fin m, (if 0 ≤ a.castSucc.val ∧ a.castSucc.val + 1 = b.castSucc.val then (uc z).val a.castSucc b.castSucc else 0) = 0 := fun b => by
    split_ifs with hc
    · rw [uc_val_apply_castSucc, Matrix.one_apply, if_neg]
      intro e; rw [e] at hc; simp at hc
    · rfl
  simp only [h2, Finset.sum_const_zero, zero_add, uc_val_castSucc_last]
  simp

lemma sup_h (h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) : sup 0 (uc (h.val.mulVec x)) = ∑ i, ArchimedeanWhittaker.lastRow₃ h i * x i := by
  rw [superdiagonalSum_unipotentColumn]
  unfold ArchimedeanWhittaker.lastRow₃
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
