import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCellSmoothness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellBlockCoordinates
open GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

lemma cel_iff_det_Bk_ne_zero (g : GL (Fin (m + 1)) 𝕜) : InLastColumnCell g ↔ (LowerLeftBlock₅ g.val).det ≠ 0 := by
  show IsUnit (LowerLeftBlock₅ g.val) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma cellLeviPart_val (g : GL (Fin (m + 1)) 𝕜) (h : (LowerLeftBlock₅ g.val).det ≠ 0) : (lowerLeftBlock₆ g).val = LowerLeftBlock₅ g.val := by
  have hu : IsUnit (of fun a b : Fin m => g.val a.succ b.castSucc) := (cel_iff_det_Bk_ne_zero g).mpr h
  unfold lowerLeftBlock₆ gm
  rw [dif_pos hu]
  rfl

lemma cellUnipotentCoordinate_eq (g : GL (Fin (m + 1)) 𝕜) (h : (LowerLeftBlock₅ g.val).det ≠ 0) : cxp g = xk g.val := by
  unfold cxp xk
  rw [Matrix.coe_units_inv, cellLeviPart_val g h]
  rfl

lemma cap_eq (g : GL (Fin (m + 1)) 𝕜) (h : (LowerLeftBlock₅ g.val).det ≠ 0) : cap g = ak g.val := by
  unfold cap ak
  rw [cellUnipotentCoordinate_eq g h]

lemma val_mul_diagonal_entry {k : ℕ} (y : GL (Fin k) 𝕜) (t : Fin k → 𝕜ˣ) (a c : Fin k) : (y * dg t).val a c = y.val a c * (t c).val := by
  rw [Units.val_mul]
  show (y.val * diagonal fun i => (t i).val) a c = _
  rw [Matrix.mul_diagonal]

lemma uni_unit {k : ℕ} (Y : Fin k → Fin k → 𝕜) (h : ∀ a b : Fin k, b ≤ a → Y a b = if a = b then 1 else 0) : IsUnit (of Y) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [h]
  · intro i j hij
    have hij' : j < i := hij
    have : (of Y) i j = Y i j := rfl
    rw [this, h i j hij'.le, if_neg (ne_of_gt hij')]

lemma low_blk (y : GL (Fin (m + 1)) 𝕜) (hy : Uni y) : ∃ y' : GL (Fin m) 𝕜, Uni y' ∧ ∀ a c, y'.val a c = y.val a.succ c.succ := by
  have hY : ∀ a b : Fin m, b ≤ a → y.val a.succ b.succ = if a = b then 1 else 0 := by
    intro a b hab
    rw [hy _ _ (Fin.succ_le_succ_iff.mpr hab)]
    simp [Fin.succ_inj]
  exact ⟨(uni_unit _ hY).unit, fun a b hab => hY a b hab, fun a c => rfl⟩

lemma rows (y : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ) (g : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (y' : GL (Fin m) 𝕜) (hy' : ∀ a c, y'.val a c = y.val a.succ c.succ)
    (a : Fin m) (k : Fin (m + 1)) : (y * dg t * g).val a.succ k = ∑ c : Fin m, (y' * dg fun i => t i.succ).val a c * g.val c.succ k := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, val_mul_diagonal_entry, hy _ _ (Fin.zero_le _), if_neg (Fin.succ_ne_zero a)]
  simp only [zero_mul, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [val_mul_diagonal_entry, val_mul_diagonal_entry, hy']

lemma cellBlock_unipotent_mul_diagonal_mul (y : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ) (g : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (y' : GL (Fin m) 𝕜) (hy' : ∀ a c, y'.val a c = y.val a.succ c.succ) :
    LowerLeftBlock₅ (y * dg t * g).val = (y' * dg fun i => t i.succ).val * LowerLeftBlock₅ g.val := by
  ext a b
  rw [Matrix.mul_apply]
  exact rows y t g hy y' hy' a b.castSucc

lemma cellColumn_unipotent_mul_diagonal_mul (y : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ) (g : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (y' : GL (Fin m) 𝕜) (hy' : ∀ a c, y'.val a c = y.val a.succ c.succ) :
    ck (y * dg t * g).val = (y' * dg fun i => t i.succ).val.mulVec (ck g.val) := by
  funext a
  rw [Matrix.mulVec, dotProduct]
  exact rows y t g hy y' hy' a (Fin.last m)

lemma det_val_ne_zero₂ {k : ℕ} (h : GL (Fin k) 𝕜) : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero

lemma xk_uni_mul_dg_mul (y : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ) (g : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (y' : GL (Fin m) 𝕜) (hy' : ∀ a c, y'.val a c = y.val a.succ c.succ)
    (h : (LowerLeftBlock₅ g.val).det ≠ 0) : xk (y * dg t * g).val = xk g.val := by
  have h' : (LowerLeftBlock₅ (y * dg t * g).val).det ≠ 0 := by
    rw [cellBlock_unipotent_mul_diagonal_mul y t g hy y' hy', Matrix.det_mul]; exact mul_ne_zero (det_val_ne_zero₂ _) h
  have e : ck (y * dg t * g).val = (LowerLeftBlock₅ (y * dg t * g).val).mulVec (xk g.val) := by
    rw [cellColumn_unipotent_mul_diagonal_mul y t g hy y' hy', cellBlock_unipotent_mul_diagonal_mul y t g hy y' hy', ← Matrix.mulVec_mulVec, Bk_mulVec_xk_eq_ck _ h]
  conv_lhs => unfold xk
  rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h'), Matrix.one_mulVec]

lemma cellScalar_unipotent_mul_diagonal_mul (y : GL (Fin (m + 1)) 𝕜) (t : Fin (m + 1) → 𝕜ˣ) (g : GL (Fin (m + 1)) 𝕜) (hy : Uni y) (y' : GL (Fin m) 𝕜) (hy' : ∀ a c, y'.val a c = y.val a.succ c.succ)
    (h : (LowerLeftBlock₅ g.val).det ≠ 0) : ak (y * dg t * g).val = (t 0).val * ak g.val := by
  have r0 : ∀ k, (y * dg t * g).val 0 k = (t 0).val * g.val 0 k + ∑ c : Fin m, (y * dg t).val 0 c.succ * g.val c.succ k := by
    intro k
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, val_mul_diagonal_entry, hy 0 0 le_rfl, if_pos rfl, one_mul]
  unfold ak
  rw [xk_uni_mul_dg_mul y t g hy y' hy' h]
  simp only [r0]
  have hs : ∀ c : Fin m, g.val c.succ (Fin.last m) = ∑ b : Fin m, g.val c.succ b.castSucc * xk g.val b := by
    intro c
    have := congrFun (Bk_mulVec_xk_eq_ck g.val h) c
    rw [Matrix.mulVec, dotProduct] at this
    exact this.symm
  have e2 : ∑ b : Fin m, (∑ c : Fin m, (y * dg t).val 0 c.succ * g.val c.succ b.castSucc) * xk g.val b = ∑ c : Fin m, (y * dg t).val 0 c.succ * g.val c.succ (Fin.last m) := by
    simp only [hs, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [add_mul, Finset.sum_add_distrib]
  rw [e2, mul_sub, Finset.mul_sum]
  have e3 : ∀ b : Fin m, (t 0).val * g.val 0 b.castSucc * xk g.val b = (t 0).val * (g.val 0 b.castSucc * xk g.val b) := fun b => by ring
  simp only [e3]
  ring

end GeneralLinearForms.Proofs₂.CellBlockCoordinates
