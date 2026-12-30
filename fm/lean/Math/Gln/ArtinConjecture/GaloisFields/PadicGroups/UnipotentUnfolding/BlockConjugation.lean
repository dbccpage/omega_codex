import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.ChartEntries
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

abbrev companionShiftMatrix (t : x.K) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K :=
  ArtinGalois.LocalZetaUnfolding.cm (n := m + 1) fun i => if i.val = 0 then t else 0

section entries
variable (t : x.K) (i k : Fin m)
theorem cm_0c : companionShiftMatrix (m := m) t 0 k.castSucc = 0 := by
  simp only [ArtinGalois.LocalZetaUnfolding.cm, of_apply]
  split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> omega
theorem cm_sc : companionShiftMatrix (m := m) t i.succ k.castSucc = if i = k then 1 else 0 := by
  simp only [ArtinGalois.LocalZetaUnfolding.cm, of_apply]
  split_ifs with h1 h2 h3 h3 <;> simp_all [Fin.ext_iff] <;> omega
theorem cm_0l : companionShiftMatrix (m := m) t 0 (Fin.last m) = t := by
  simp [ArtinGalois.LocalZetaUnfolding.cm]
theorem cm_sl : companionShiftMatrix (m := m) t i.succ (Fin.last m) = 0 := by
  simp [ArtinGalois.LocalZetaUnfolding.cm]
end entries

def companionShiftInverse (t : x.K) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K := of fun i j =>
  if j.val = 0 then (if i.val = m then t⁻¹ else 0) else if j.val = i.val + 1 then 1 else 0

theorem companionShiftMatrix_mul_diagonal {t : x.K} (ht : t ≠ 0) : companionShiftMatrix (m := m) t * companionShiftInverse t = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [mul_apply, Fin.sum_univ_castSucc]
  have d1 : ∀ k : Fin m, companionShiftInverse (m := m) t k.castSucc 0 = 0 := fun k => by
    simp only [companionShiftInverse, of_apply]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have d2 : ∀ k l : Fin m, companionShiftInverse (m := m) t k.castSucc l.succ = if k = l then 1 else 0 := fun k l => by
    simp only [companionShiftInverse, of_apply]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have d3 : companionShiftInverse (m := m) t (Fin.last m) 0 = t⁻¹ := by simp [companionShiftInverse]
  have d4 : ∀ l : Fin m, companionShiftInverse (m := m) t (Fin.last m) l.succ = 0 := fun l => by
    simp only [companionShiftInverse, of_apply]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [cm_0c, cm_0l, d3, ht]
    | succ j => simp [cm_0c, cm_0l, d4, one_apply, (Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [cm_sc, cm_sl, d1]
    | succ j => simp [cm_sc, cm_sl, d2, one_apply]

def CompanionShiftGL {t : x.K} (ht : t ≠ 0) : x.G (m + 1) :=
  ⟨companionShiftMatrix t, companionShiftInverse t, companionShiftMatrix_mul_diagonal ht, by
    rw [← Matrix.inv_eq_right_inv (companionShiftMatrix_mul_diagonal ht)]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse (companionShiftMatrix_mul_diagonal ht))⟩

theorem Cg_inv_val {t : x.K} (ht : t ≠ 0) : ((CompanionShiftGL (m := m) ht)⁻¹).val = (companionShiftMatrix t)⁻¹ :=
  (Matrix.inv_eq_right_inv (companionShiftMatrix_mul_diagonal ht)).symm

theorem companionShiftGL_mul_unipotent_block {t : x.K} (ht : t ≠ 0) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) : CompanionShiftGL ht * eN b = lowerRightUnipotentBlock b * CompanionShiftGL ht := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul, mul_apply, mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [CompanionShiftGL, eN, lowerRightUnipotentBlock]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp [cm_0c, cm_0l, cm_sl, leftChart_entry_last_last, cRm_00, cRm_0s]
    | cast j => simp [cm_0c, cm_0l, cm_sc, cLm_lc, cRm_00, cRm_0s]
  | succ i =>
    induction j using Fin.lastCases with
    | last => simp [cm_sc, cm_sl, cm_0l, cLm_cl, cRm_s0, rightChart_entry_succ_succ]
    | cast j => simp [cm_sc, cm_sl, cm_0c, cLm_cc, cLm_lc, cRm_s0, rightChart_entry_succ_succ]

end ArtinGaloisProofs.z6swap
