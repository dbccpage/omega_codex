import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.BottomRowsOfSection
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section S
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

include H in
theorem eq_vecMul_lowerLeftUnipotent_sub_one (y₂ : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) :
    extendByZeroFin n (fun c : Fin r => if h : j + r - n ≤ c.val then 2 * Q.dv * t ⟨c.val - (j + r - n), by omega⟩ else 0) =
      (extendByZeroFin n y₂ + tE n j t) ᵥ* (Q.sX n r (Q.shiftedIndicatorMatrix n r j) - 1) := by
  obtain ⟨h2r, hrj, hjn, hl⟩ := H
  funext c
  simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.add_apply]
  by_cases hc : c.val < r
  · rw [Finset.sum_eq_single ⟨n - r + c.val, by omega⟩]
    · have hne : (⟨n - r + c.val, by omega⟩ : Fin n) ≠ c := fun e => by rw [Fin.ext_iff] at e; simp at e; omega
      simp only [extendByZeroFin, tE, QS.sX, QS.shiftedIndicatorMatrix, Matrix.of_apply, if_neg hne, sub_zero]
      by_cases hlc : j + r - n ≤ c.val
      · have e1 : (⟨n - r + c.val - j, by omega⟩ : Fin (n - j)) = ⟨c.val - (j + r - n), by omega⟩ := by
          ext; simp; omega
        simp only [hc, hlc, dite_true, show ¬ (n - r + c.val < r) by omega, dite_false, zero_add,
          show j ≤ n - r + c.val by omega, show r ≤ n - r + c.val by omega, true_and,
          show n - r + c.val - r = n - 2 * r + c.val by omega, and_self, if_true, map_one, mul_one, e1]
        ring
      · simp only [hc, hlc, dite_true, dite_false, show ¬ (n - r + c.val < r) by omega, zero_add,
          show r ≤ n - r + c.val by omega, true_and, and_false, if_false, map_zero, mul_zero]
    · intro b _ hb
      simp only [QS.sX, QS.shiftedIndicatorMatrix, Matrix.of_apply]
      by_cases hbc : b = c
      · rw [if_pos hbc, if_pos hbc, sub_self, mul_zero]
      · rw [if_neg hbc, if_neg hbc, sub_zero]
        split_ifs with h1 h2
        · exfalso; apply hb; ext; simp; omega
        · rw [map_zero, mul_zero, mul_zero]
        · rw [mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [show extendByZeroFin n (fun c : Fin r => if h : j + r - n ≤ c.val then 2 * Q.dv * t ⟨c.val - (j + r - n), by omega⟩ else 0) c = 0
      by simp [extendByZeroFin, hc]]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    simp only [QS.sX, Matrix.of_apply]
    by_cases hbc : b = c
    · rw [if_pos hbc, if_pos hbc, sub_self, mul_zero]
    · rw [if_neg hbc, if_neg hbc, dif_neg (by omega), sub_zero, mul_zero]

include H in
theorem sX_eJS_mul_rowU (ξ y₁ : Fin r → Q.x.K) (t : Fin (n - j) → Q.x.K) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) * oneAddRowMatrix n (j - 1) (extendByZeroFin n (y2F (Q := Q) ξ y₁ t) + tE n j t) =
      oneAddRowMatrix n (j - 1) (extendByZeroFin n (y₁ - ξ) + tE n j t) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  set v : Fin r → Q.x.K := fun c => if h : j + r - n ≤ c.val then 2 * Q.dv * t ⟨c.val - (j + r - n), by omega⟩ else 0
    with hvdef
  have hR := oneAddRowMatrix_mul_lowerLeftUnipotent Q n r j hrj hjn.le (Q.shiftedIndicatorMatrix n r j) (extendByZeroFin n (y2F (Q := Q) ξ y₁ t) + tE n j t) v
    (eq_vecMul_lowerLeftUnipotent_sub_one H (y2F (Q := Q) ξ y₁ t) t)
  have hS : Q.sX n r (Q.shiftedIndicatorMatrix n r j) * oneAddRowMatrix n (j - 1) (extendByZeroFin n (y2F (Q := Q) ξ y₁ t) + tE n j t) =
      lowerUnipotentRow n r j (-v) * (oneAddRowMatrix n (j - 1) (extendByZeroFin n (y2F (Q := Q) ξ y₁ t) + tE n j t) * Q.sX n r (Q.shiftedIndicatorMatrix n r j)) := by
    rw [hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rowUnipotent_mul_rowUnipotent n r j hrj, neg_add_cancel, rowUnipotent_zero n r j hrj,
      Matrix.one_mul]
  rw [sX_shiftedIndicatorMatrix_pred Q n r j h2r hrj hjn hl, Matrix.mul_assoc, hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    rowUnipotent_mul_rowUnipotent n r j hrj]
  congr 1
  rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj]
  show oneAddRowMatrix n (j - 1) (extendByZeroFin n _) * oneAddRowMatrix n (j - 1) _ = _
  rw [oneAddRowMatrix_mul_oneAddRowMatrix _ _ _ _ (extendByZeroFin_dotProduct_basisVec n _ _ (by omega))]
  congr 1
  funext c
  simp only [Pi.add_apply, extendByZeroFin, y2F, hvdef, Pi.sub_apply, Pi.neg_apply]
  split_ifs <;> ring

end S
end ArtinGaloisProofs.StepLeftSideReduction
