import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BlockEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

theorem sum_low {A : Type} [AddCommMonoid A] {N r : ℕ} (h : r ≤ N) (f : Fin N → A)
    (hf : ∀ j : Fin N, r ≤ j.val → f j = 0) : ∑ j, f j = ∑ m : Fin r, f ⟨m.val, by omega⟩ := by
  let g : ℕ → A := fun i => if hi : i < N then f ⟨i, hi⟩ else 0
  have e1 : ∑ j, f j = ∑ i ∈ Finset.range N, g i := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, dif_pos j.2]
  have e2 : ∑ m : Fin r, f ⟨m.val, by omega⟩ = ∑ i ∈ Finset.range r, g i := by
    rw [← Fin.sum_univ_eq_sum_range g r]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g, dif_pos (show m.val < N by omega)]
  rw [e1, e2]
  symm
  apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  intro i hi hni
  simp only [Finset.mem_range] at hi hni
  simp only [g, dif_pos hi]
  exact hf _ (by simp only; omega)

section mat
variable {R : Type} [CommRing R] {N r : ℕ}

def UpperLeftBlockMatrix (N r : ℕ) (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem Mb_apply_of_lt (a : Matrix (Fin r) (Fin r) R) {i j : Fin N} (hi : i.val < r) (hj : j.val < r) :
    UpperLeftBlockMatrix N r a i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [UpperLeftBlockMatrix, of_apply, dif_pos (And.intro hi hj)]

theorem Mb_apply_of_not_lt (a : Matrix (Fin r) (Fin r) R) {i j : Fin N} (h : ¬ (i.val < r ∧ j.val < r)) :
    UpperLeftBlockMatrix N r a i j = if i = j then 1 else 0 := by
  simp only [UpperLeftBlockMatrix, of_apply, dif_neg h]

theorem ne_of_val {i j : Fin N} (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Fin.val e)

theorem upperLeftBlockMatrix_mul (h : r ≤ N) (a b : Matrix (Fin r) (Fin r) R) : UpperLeftBlockMatrix N r a * UpperLeftBlockMatrix N r b = UpperLeftBlockMatrix N r (a * b) := by
  ext i j
  rw [mul_apply]
  by_cases hi : i.val < r
  · rw [sum_low h _ (fun l hl => by
      rw [Mb_apply_of_not_lt a (fun c => by omega), if_neg (ne_of_val (by omega)), zero_mul])]
    by_cases hj : j.val < r
    · rw [Mb_apply_of_lt _ hi hj, mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Mb_apply_of_lt _ hi (by simp only; omega), Mb_apply_of_lt _ (by simp only; omega) hj]
    · rw [Mb_apply_of_not_lt _ (fun c => hj c.2), if_neg (ne_of_val (by omega))]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Mb_apply_of_not_lt b (fun c => hj c.2), if_neg (ne_of_val (by simp only; omega)), mul_zero]
  · rw [Finset.sum_eq_single i (fun l _ hl => by rw [Mb_apply_of_not_lt a (fun c => hi c.1), if_neg (Ne.symm hl) , zero_mul])
      (fun hh => absurd (Finset.mem_univ _) hh)]
    rw [Mb_apply_of_not_lt a (fun c => hi c.1), if_pos rfl, one_mul, Mb_apply_of_not_lt _ (fun c => hi c.1), Mb_apply_of_not_lt _ (fun c => hi c.1)]

theorem upperLeftBlockMatrix_one : UpperLeftBlockMatrix N r (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j
  by_cases h : i.val < r ∧ j.val < r
  · rw [Mb_apply_of_lt _ h.1 h.2, one_apply, one_apply]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg e, if_neg (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e')))]
  · rw [Mb_apply_of_not_lt _ h, one_apply]

theorem isUnit_Mb (h : r ≤ N) (a : GL (Fin r) R) : IsUnit (UpperLeftBlockMatrix N r a.val) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := UpperLeftBlockMatrix N r (a⁻¹).val)
    (by rw [upperLeftBlockMatrix_mul h, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlockMatrix_one]))

end mat

end ArtinGaloisProofs.SliceLevelBound
