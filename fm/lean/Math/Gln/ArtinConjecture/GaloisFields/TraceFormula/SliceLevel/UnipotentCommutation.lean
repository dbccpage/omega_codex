import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BlockMatrix
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k]

theorem unitOfMatrix_val {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h : IsUnit M) : (GlobalChoices.un M : RamanujanSelberg.G k N).val = M := by
  unfold GlobalChoices.un; rw [dif_pos h]; rfl

def SliceUnipotentMatrix (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0

theorem uB_eq_un_Um (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    uB g N r b = GlobalChoices.un (SliceUnipotentMatrix g N r b) := rfl

theorem emb_def (N r : ℕ) (a : RamanujanSelberg.G k r) : emb N r a = GlobalChoices.un (UpperLeftBlockMatrix N r a.val) := rfl

theorem isUnit_sliceUnipotentMatrix (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : IsUnit (SliceUnipotentMatrix g N r b) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have ht : (SliceUnipotentMatrix g N r b).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    simp only [SliceUnipotentMatrix, of_apply, if_neg (ne_of_gt hij)]
    rw [dif_neg (fun h => absurd h.1 (not_lt.2 hij.le))]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [SliceUnipotentMatrix]

variable {g : GlobalChoices k} {N r : ℕ}

theorem index_cond_of_lt_of_le (hr : 2 * r ≤ N) {l j : Fin N} (hl : l.val < r) (hj : r ≤ j.val) :
    l < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ l.val ∧ ¬ (r ≤ l.val ∧ j.val < N - r) := by
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [Fin.lt_def]; omega

theorem U_low (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) {l j : Fin N} (hj : j.val < r) :
    SliceUnipotentMatrix g N r b l j = if l = j then 1 else 0 := by
  simp only [SliceUnipotentMatrix, of_apply]
  by_cases e : l = j
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, dif_neg (fun h => h.2.1 hj)]

theorem U_col (hr : 2 * r ≤ N) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) {l j : Fin N}
    (hl : l.val < r) (hj : r ≤ j.val) : SliceUnipotentMatrix g N r b l j = b.2 ⟨(l, j), index_cond_of_lt_of_le hr hl hj⟩ := by
  have h := index_cond_of_lt_of_le hr hl hj
  simp only [SliceUnipotentMatrix, of_apply]
  rw [if_neg (ne_of_lt h.1), dif_pos ⟨h.1, h.2.1, h.2.2.1⟩, dif_neg h.2.2.2]

theorem unipotent_lowerLeft_eq_zero (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) {i j : Fin N} (hi : r ≤ i.val) (hj : j.val < r) :
    SliceUnipotentMatrix g N r b i j = 0 := by
  rw [U_low b hj, if_neg (ne_of_val (by omega))]

theorem U_high (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) {i j : Fin N}
    (hi : r ≤ i.val) : SliceUnipotentMatrix g N r (sig g N r hr p b) i j = SliceUnipotentMatrix g N r b i j := by
  have hi' : ¬ i.val < r := by omega
  simp only [SliceUnipotentMatrix, of_apply, sig, dif_neg hi']

theorem U_sig (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) {i j : Fin N}
    (hi : i.val < r) (hj : r ≤ j.val) :
    SliceUnipotentMatrix g N r (sig g N r hr p b) i j = ∑ m : Fin r, p.val ⟨i.val, hi⟩ m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ j := by
  rw [U_col hr _ hi hj]
  simp only [sig, dif_pos hi]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [U_col hr b (by simp only; omega) hj]

theorem Mb_mul_Um_eq_Um_mul_Mb (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    UpperLeftBlockMatrix N r p.val * SliceUnipotentMatrix g N r b = SliceUnipotentMatrix g N r (sig g N r hr p b) * UpperLeftBlockMatrix N r p.val := by
  have hrN : r ≤ N := by omega
  ext i j
  rw [mul_apply, mul_apply]
  by_cases hi : i.val < r
  · rw [sum_low hrN _ (fun l hl => by
      rw [Mb_apply_of_not_lt _ (fun c => by omega), if_neg (ne_of_val (by omega)), zero_mul])]
    by_cases hj : j.val < r
    · rw [sum_low hrN _ (fun l hl => by rw [Mb_apply_of_not_lt _ (fun c => by omega), if_neg (ne_of_val (by omega)), mul_zero])]
      trans p.val ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩ (fun m _ hm => ?_) (by simp)]
        · rw [Mb_apply_of_lt _ hi (by simp only; omega), U_low _ hj, if_pos (Fin.ext rfl), mul_one]
        · rw [U_low _ hj, if_neg (fun e => hm (Fin.ext (by simpa using congrArg Fin.val e))), mul_zero]
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩ (fun m _ hm => ?_) (by simp)]
        · rw [Mb_apply_of_lt _ (by simp only; omega) hj, U_low _ (by simp only; omega), if_pos (Fin.ext rfl), one_mul]
        · rw [U_low _ (by simp only; omega), if_neg (fun e => hm (Fin.ext (by simpa using (congrArg Fin.val e).symm))),
            zero_mul]
    · rw [Finset.sum_eq_single j (fun l _ hl => by rw [Mb_apply_of_not_lt _ (fun c => hj c.2), if_neg hl, mul_zero])
        (fun hh => absurd (Finset.mem_univ _) hh), Mb_apply_of_not_lt _ (fun c => hj c.2), if_pos rfl, mul_one,
        U_sig hr p b hi (by omega)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Mb_apply_of_lt _ hi (by simp only; omega)]
  · rw [Finset.sum_eq_single i (fun l _ hl => by rw [Mb_apply_of_not_lt _ (fun c => hi c.1), if_neg (Ne.symm hl), zero_mul])
      (fun hh => absurd (Finset.mem_univ _) hh), Mb_apply_of_not_lt _ (fun c => hi c.1), if_pos rfl, one_mul]
    by_cases hj : j.val < r
    · rw [unipotent_lowerLeft_eq_zero b (by omega) hj]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < r
      · rw [unipotent_lowerLeft_eq_zero _ (by omega) hl, zero_mul]
      · rw [Mb_apply_of_not_lt _ (fun c => hl c.1), if_neg (ne_of_val (by omega)), mul_zero]
    · rw [Finset.sum_eq_single j (fun l _ hl => by rw [Mb_apply_of_not_lt _ (fun c => hj c.2), if_neg hl, mul_zero])
        (fun hh => absurd (Finset.mem_univ _) hh), Mb_apply_of_not_lt _ (fun c => hj c.2), if_pos rfl, mul_one,
        U_high hr p b (by omega)]

end ArtinGaloisProofs.SliceLevelBound
