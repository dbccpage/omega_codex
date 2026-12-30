import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.FourierCoordinate

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def FirstRowMatrix₆ (t : 𝕜) (c : Fin (l + 1) → 𝕜) : Mx (l + 2) 𝕜 := fun a b => if a.val = 0 then (Fin.cons t c : Fin (l + 2) → 𝕜) b else if a = b then 1 else 0

theorem cons_cons_eq_firstRowMatrix (t : 𝕜) (c : Fin (l + 1) → 𝕜) : (Fin.cons (Fin.cons t c : Fin (l + 2) → 𝕜) (ShiftedStandardRows : Fin (l + 1) → Fin (l + 2) → 𝕜) : Mx (l + 2) 𝕜) = FirstRowMatrix₆ t c := by
  funext a b
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [FirstRowMatrix₆]
  · simp [FirstRowMatrix₆, ShiftedStandardRows, Pi.single_apply, eq_comm]

theorem det_firstRowMatrix₂ (t : 𝕜) (c : Fin (l + 1) → 𝕜) : (of (FirstRowMatrix₆ t c)).det = t := by
  rw [Matrix.det_of_upperTriangular]
  · rw [Fin.prod_univ_succ]; simp [FirstRowMatrix₆]
  · intro a b hab
    have h1 : b.val < a.val := hab
    have h2 : a.val ≠ 0 := by omega
    have h3 : a ≠ b := fun e => by subst e; omega
    simp [FirstRowMatrix₆, h2, h3]

def CornerEntryMatrix₂ (t : 𝕜) : Mx (l + 2) 𝕜 := fun a b =>
  if b.val = 0 then (if a.val = 0 then t else if h : a.val - 1 < 0 then (0 : Fin 0 → 𝕜) ⟨a.val - 1, h⟩ else 0) else if a = b then 1 else 0
theorem cj_zero_eq_gm_firstDiagonal (t : 𝕜) : (cj 0 t 0 : GL (Fin (l + 2)) 𝕜) = gm (CornerEntryMatrix₂ t) := rfl
theorem firstDiagonal_eq_diagonal (t : 𝕜) : of (CornerEntryMatrix₂ t : Mx (l + 2) 𝕜) = Matrix.diagonal fun b : Fin (l + 2) => if b.val = 0 then t else 1 := by
  ext a b
  simp only [of_apply, CornerEntryMatrix₂, Matrix.diagonal_apply]
  by_cases hb : b.val = 0
  · by_cases ha : a.val = 0
    · have : a = b := Fin.ext (by omega)
      simp [hb, ha, this]
    · have : a ≠ b := fun e => ha (by rw [e]; exact hb)
      simp [hb, ha, this]
  · by_cases h : a = b
    · subst h; simp [hb]
    · simp [hb, h]
theorem det_firstDiagonal (t : 𝕜) : (of (CornerEntryMatrix₂ t : Mx (l + 2) 𝕜)).det = t := by
  rw [firstDiagonal_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_succ]; simp

theorem fac (t : 𝕜) (c : Fin (l + 1) → 𝕜) (ht : t ≠ 0) : (gm (FirstRowMatrix₆ t c) : GL (Fin (l + 2)) 𝕜) = gm (FirstRowMatrix₆ 1 c) * cj 0 t 0 := by
  apply Units.ext
  rw [Units.val_mul, cj_zero_eq_gm_firstDiagonal, gm_val _ (by rw [det_firstRowMatrix₂]; exact ht), gm_val _ (by rw [det_firstRowMatrix₂]; exact one_ne_zero), gm_val _ (by rw [det_firstDiagonal]; exact ht), firstDiagonal_eq_diagonal]
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [of_apply, FirstRowMatrix₆]
  refine Fin.cases ?_ (fun j => ?_) b
  · by_cases ha : a.val = 0
    · simp [ha]
    · have : a ≠ 0 := fun e => ha (by rw [e]; rfl)
      simp [ha, this]
  · simp

theorem unipotent_firstRowMatrix_one (c : Fin (l + 1) → 𝕜) : Uni (gm (FirstRowMatrix₆ 1 c) : GL (Fin (l + 2)) 𝕜) ∧ sup 0 (gm (FirstRowMatrix₆ 1 c) : GL (Fin (l + 2)) 𝕜) = c 0 := by
  have hv : (gm (FirstRowMatrix₆ 1 c) : GL (Fin (l + 2)) 𝕜).val = of (FirstRowMatrix₆ 1 c) := gm_val _ (by rw [det_firstRowMatrix₂]; exact one_ne_zero)
  constructor
  · intro a b hab
    rw [hv]
    simp only [of_apply, FirstRowMatrix₆]
    by_cases ha : a.val = 0
    · have hb : b = 0 := Fin.ext (by have : b.val ≤ a.val := hab; simp only [Fin.val_zero]; omega)
      have ha' : a = 0 := Fin.ext ha
      simp [ha', hb]
    · simp [ha]
  · unfold sup
    rw [hv, Finset.sum_eq_single 0, Finset.sum_eq_single 1]
    · simp [FirstRowMatrix₆]
    · intro b _ hb
      have : ¬ ((0 : Fin (l + 2)).val + 1 = b.val) := fun e => hb (Fin.ext (by simp only [Fin.val_zero, Fin.val_one] at e ⊢; omega))
      rw [if_neg (fun e => this e.2)]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : a.val ≠ 0 := fun e => ha (Fin.ext e)
      split_ifs with h
      · have : a ≠ b := fun e => by rw [e] at h; omega
        simp [FirstRowMatrix₆, h0, this]
      · rfl
    · simp

end GeneralLinearForms.Proofs₂.RowReductionLeftSide
