import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ChangeOfVariables

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem gm_val {n : ℕ} (M : Mx n 𝕜) (h : (of M).det ≠ 0) : (gm M).val = of M := by
  have hu : IsUnit (of M) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  unfold gm; rw [dif_pos hu]; rfl

def FirstRowFactor (t : 𝕜) (y : Fin l → 𝕜) : Mx (l + 2) 𝕜 := fun a b =>
  if a.val = 0 then (if b.val = 0 then t else if h : 0 + 2 ≤ b.val then y ⟨b.val - (0 + 2), by have := b.isLt; omega⟩ else 0) else if a = b then 1 else 0
def ElementaryUnipotentFactor (r : 𝕜) : Mx (l + 2) 𝕜 := fun i k => if i = k then 1 else if i.val = 0 ∧ k.val = 1 then r else 0

theorem uj_zero_eq_gm_firstRowFactor (t : 𝕜) (y : Fin l → 𝕜) : (uj 0 t y : GL (Fin (l + 2)) 𝕜) = gm (FirstRowFactor t y) := rfl
theorem transvection_eq_gm_elementaryUnipotentFactor (r : 𝕜) : (tv 0 1 r : GL (Fin (l + 2)) 𝕜) = gm (ElementaryUnipotentFactor r) := rfl

theorem det_firstRowFactor (t : 𝕜) (y : Fin l → 𝕜) : (of (FirstRowFactor t y)).det = t := by
  rw [Matrix.det_of_upperTriangular]
  · rw [Fin.prod_univ_succ]; simp [FirstRowFactor]
  · intro a b hab
    have h1 : b.val < a.val := hab
    have h2 : a.val ≠ 0 := by omega
    have h3 : a ≠ b := fun e => by subst e; omega
    simp [FirstRowFactor, h2, h3]

theorem Vm_eq_transvection (r : 𝕜) : of (ElementaryUnipotentFactor r : Mx (l + 2) 𝕜) = Matrix.transvection 0 1 r := by
  ext i k
  simp only [of_apply, ElementaryUnipotentFactor, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : i = k
  · subst h
    have : ¬ ((0 : Fin (l + 2)) = i ∧ (1 : Fin (l + 2)) = i) := fun ⟨a, b⟩ => by rw [← a] at b; exact absurd b (by simp [Fin.ext_iff])
    simp [this]
  · have e : (i.val = 0 ∧ k.val = 1) ↔ ((0 : Fin (l + 2)) = i ∧ (1 : Fin (l + 2)) = k) := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; constructor <;> (rintro ⟨a, b⟩; exact ⟨a.symm, b.symm⟩)
    rw [if_neg h, if_neg h, zero_add]
    exact if_congr e rfl rfl

theorem det_elementaryUnipotentFactor (r : 𝕜) : (of (ElementaryUnipotentFactor r : Mx (l + 2) 𝕜)).det = 1 := by
  rw [Vm_eq_transvection]; exact Matrix.det_transvection_of_ne 0 1 (by simp [Fin.ext_iff]) r

theorem row (t r : 𝕜) (y : Fin l → 𝕜) (a b : Fin (l + 2)) :
    (of (FirstRowFactor t y) * of (ElementaryUnipotentFactor r : Mx (l + 2) 𝕜) : Matrix (Fin (l + 2)) (Fin (l + 2)) 𝕜) a b = if a.val = 0 then RowChangeOfVariables (r, t, y) b else if a = b then 1 else 0 := by
  rw [Vm_eq_transvection, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  refine Fin.cases ?_ (fun b' => Fin.cases ?_ (fun j => ?_) b') b
  · rw [Matrix.mul_single_apply_of_ne r 0 1 a 0 (by simp [Fin.ext_iff]) _]
    simp [FirstRowFactor, RowChangeOfVariables]
  · have : (Fin.succ (0 : Fin (l + 1))) = (1 : Fin (l + 2)) := rfl
    rw [this, Matrix.mul_single_apply_same]
    by_cases ha : a.val = 0
    · simp [FirstRowFactor, RowChangeOfVariables, ha]
    · have h0 : a ≠ 0 := fun e => ha (by rw [e]; rfl)
      simp [FirstRowFactor, ha, h0]
  · rw [Matrix.mul_single_apply_of_ne r 0 1 a j.succ.succ (by simp [Fin.ext_iff]) _]
    simp [FirstRowFactor, RowChangeOfVariables]

end GeneralLinearForms.Proofs₂.RowReductionRightSide
