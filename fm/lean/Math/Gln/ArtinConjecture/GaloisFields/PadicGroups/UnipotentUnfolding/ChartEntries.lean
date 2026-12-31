import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.ChartProducts
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

section entries
variable (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (v : Fin m → x.K) (i j : Fin m)

theorem cLm_cc : (uM (cL m (b, v))).val i.castSucc j.castSucc = (uM b).val i j := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, cL_apply, Fin.castSucc_lt_castSucc_iff,
    Fin.val_castSucc, one_apply, Fin.castSucc_inj]
  by_cases l : i < j
  · rw [dif_pos l, dif_pos l, dif_neg j.isLt.ne]
  · rw [dif_neg l, dif_neg l]
theorem cLm_cl : (uM (cL m (b, v))).val i.castSucc (Fin.last m) = v i := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, cL_apply,
    one_apply_ne (Fin.castSucc_lt_last i).ne, zero_add, dif_pos (Fin.castSucc_lt_last i), Fin.val_last, dif_pos]
  rfl
theorem cLm_lc : (uM (cL m (b, v))).val (Fin.last m) j.castSucc = 0 := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply,
    one_apply_ne (Fin.castSucc_lt_last j).ne', zero_add]
  rw [dif_neg (not_lt.2 (Fin.le_last _))]
theorem leftChart_entry_last_last : (uM (cL m (b, v))).val (Fin.last m) (Fin.last m) = 1 := by
  simp [unipotentChart_val₂, ArtinGaloisProofs.SupercuspidalFixedPlace.nM]

theorem rightChart_entry_succ_succ : (uM (cR m (b, v))).val i.succ j.succ = (uM b).val i j := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, rightChart_apply, Fin.succ_lt_succ_iff,
    Fin.val_succ, one_apply, Fin.succ_inj]
  by_cases l : i < j
  · rw [dif_pos l, dif_pos l, dif_neg (by omega)]; rfl
  · rw [dif_neg l, dif_neg l]
theorem cRm_0s : (uM (cR m (b, v))).val 0 j.succ = v j := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, rightChart_apply,
    one_apply_ne (Fin.succ_ne_zero j).symm, zero_add, dif_pos (Fin.succ_pos j), Fin.val_zero, dif_pos]
  rfl
theorem cRm_s0 : (uM (cR m (b, v))).val i.succ 0 = 0 := by
  simp only [unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, one_apply_ne (Fin.succ_ne_zero i), zero_add]
  rw [dif_neg (not_lt.2 (Fin.zero_le _))]
theorem cRm_00 : (uM (cR m (b, v))).val 0 0 = 1 := by
  simp [unipotentChart_val₂, ArtinGaloisProofs.SupercuspidalFixedPlace.nM]
end entries

theorem uM_zero_val_apply_eq_one (i j : Fin m) : (uM (0 : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K)).val i j = (1 : Matrix (Fin m) (Fin m) x.K) i j := by
  simp [unipotentChart_val₂, ArtinGaloisProofs.SupercuspidalFixedPlace.nM]

theorem eN_mul_lastColumnUnipotent (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (w : Fin m → x.K) :
    eN b * lastColumnUnipotent₃ w = lastColumnUnipotent₃ ((uM b).val *ᵥ w) * eN b := by
  rw [← uM_cL_eq_lastColumnUnipotent_mul_eN]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc]
  simp only [eN, lastColumnUnipotent₃]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [cLm_lc, leftChart_entry_last_last, cLm_cl]
    | cast j => simp [cLm_lc, leftChart_entry_last_last, cLm_cl]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [cLm_cc, cLm_cl, uM_zero_val_apply_eq_one, leftChart_entry_last_last, mulVec, dotProduct]
    | cast j => simp [cLm_cc, cLm_cl, cLm_lc, uM_zero_val_apply_eq_one, one_apply]

end ArtinGaloisProofs.z6swap
