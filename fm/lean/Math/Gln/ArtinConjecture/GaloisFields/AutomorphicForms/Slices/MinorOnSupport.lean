import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LowerLeftMinor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
def ConjStd : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), IsConj c →
  (∀ x, c (c x) = x) ∧ ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(c x).2 w‖ = ‖x.2 (conjOf w)‖
end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]
set_option linter.unusedSectionVars false

theorem unitOfMatrix_val₂ {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h : IsUnit M) : (GlobalChoices.un M).val = M := by
  unfold GlobalChoices.un; rw [dif_pos h]; rfl

theorem bar_val (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : (g.bar x).val = x.val.map g.c := rfl

theorem cpt_val (w : RamanujanSelberg.Pl k) {N : ℕ} (x : RamanujanSelberg.G k N) (i j : Fin N) : (cpt w x).val i j = (x.val i j).2 w := rfl

abbrev adelicSliceBasePoint (N r : ℕ) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) := (ArtinGalois.EllipticWhittakerLocal.blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))

theorem adelicSliceBasePoint_apply {N r : ℕ} (h : 2 * r ≤ N) (i j : Fin N) :
    (adelicSliceBasePoint (k := k) N r) i j = if j.val = sg N r i.val then 1 else 0 := by
  have := i.isLt; have := j.isLt
  rw [adelicSliceBasePoint, Matrix.map_apply]
  simp only [ArtinGalois.EllipticWhittakerLocal.blockSwapMatrix, of_apply, sg]
  split_ifs with h1 h2 h3 h4 <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp

theorem block_mul_apply_of_lower_row {N r : ℕ} (hr : 2 * r < N) (a : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hUd : ∀ i, U i i = 1) (hUr : ∀ i j : Fin N, N - r ≤ i.val → i ≠ j → U i j = 0)
    (i j : Fin N) (hi : N - r ≤ i.val) : ((blk a : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * U) i j = if i = j then 1 else 0 := by
  rw [mul_apply, Finset.sum_eq_single i]
  · simp only [blk, of_apply, dif_neg (show ¬ (i.val < r ∧ i.val < r) by omega), if_true, one_mul]
    by_cases e : i = j
    · subst e; rw [hUd, if_pos rfl]
    · rw [hUr i j hi e, if_neg e]
  · intro l _ hl
    simp only [blk, of_apply, dif_neg (show ¬ (i.val < r ∧ l.val < r) by omega), if_neg (Ne.symm hl), zero_mul]
  · simp

theorem bar_first (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (h : r ≤ N) (a : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))
    (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (hUd : ∀ i, U i i = 1) (hUc : ∀ i j : Fin N, j.val < r → i ≠ j → U i j = 0)
    (i j : Fin r) :
    (((blk a : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * U).map c) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = c (a i j) := by
  rw [Matrix.map_apply, first_block r _ U _ _ (by first | exact j.isLt | (simp only; exact j.isLt))]
  · simp only [blk, of_apply, dif_pos (And.intro i.isLt j.isLt)]
  · intro l hl
    simp only [blk, of_apply]
    rw [dif_neg (by first | omega | (simp only; omega)), if_neg (fun e => by rw [Fin.ext_iff] at e; simp only at e; omega)]
  · intro l hl
    by_cases e : l = ⟨j.val, by omega⟩
    · rw [e, hUd, if_pos rfl]
    · rw [hUc l _ (by first | exact j.isLt | (simp only; exact j.isLt)) e, if_neg e]

theorem act_low (g : GlobalChoices k) {N r : ℕ} (hr : 2 * r < N) (h : r ≤ N) (a : RamanujanSelberg.G k r) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hUd : ∀ i, U i i = 1) (hUl : ∀ i j : Fin N, j < i → U i j = 0)
    (hUr : ∀ i j : Fin N, N - r ≤ i.val → i ≠ j → U i j = 0)
    (hUc : ∀ i j : Fin N, j.val < r → i ≠ j → U i j = 0) (w : RamanujanSelberg.Pl k) :
    ArtinGalois.KA.lowMinor (cpt w (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U))).val r h =
      (cpt w (g.bar a)).val.det := by
  have hs0 : IsUnit (adelicSliceBasePoint (k := k) N r) := isUnit_of_sq (perm_sq (by omega) _ (adelicSliceBasePoint_apply (by omega)))
  have hxv : (GlobalChoices.un (blk a.val) * GlobalChoices.un U).val = blk a.val * U := by
    rw [Units.val_mul, unitOfMatrix_val₂ _ (isUnit_blk h _ a.isUnit), unitOfMatrix_val₂ _ (isUnit_unitri U hUd hUl)]
  have hxs : (GlobalChoices.un (blk a.val) * GlobalChoices.un U).val * (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val =
      adelicSliceBasePoint N r * (g.bar (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val := by
    conv_rhs => rw [← unitOfMatrix_val₂ (adelicSliceBasePoint N r) hs0]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [GlobalChoices.act, mul_assoc, mul_inv_cancel_left]
  have key : ∀ i j : Fin r, (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val
      ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩ = g.c (a.val i j) := by
    intro i j
    rw [low_rows' r _ (adelicSliceBasePoint N r) _ _ ?_ ?_ hxs i.val i.isLt h, bar_val, hxv]
    · exact bar_first g.c h a.val U hUd hUc i j
    · intro i' j' hi'
      rw [hxv]; exact block_mul_apply_of_lower_row hr _ U hUd hUr i' j' hi'
    · intro i' j' hi'
      have hsg : sg N r i'.val = i'.val - (N - r) := by
        unfold sg; rw [if_neg (by omega), if_pos hi']
      rw [adelicSliceBasePoint_apply (by omega), hsg]
      by_cases e : i'.val = j'.val + (N - r)
      · rw [if_pos e, if_pos (by omega : j'.val = i'.val - (N - r))]
      · rw [if_neg e, if_neg (by omega : ¬ j'.val = i'.val - (N - r))]
  unfold ArtinGalois.KA.lowMinor
  congr 1
  ext i j
  simp only [of_apply, cpt_val, key]
  rfl

end ArtinGaloisProofs.SliceMinorEstimates
