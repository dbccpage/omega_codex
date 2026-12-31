import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BasePoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem row_inv {M : ℕ} (U : RamanujanSelberg.G k M) (i : Fin M) (h : ∀ m, U.val i m = if i = m then 1 else 0) :
    ∀ l, (U⁻¹).val i l = if i = l then 1 else 0 := by
  intro l
  have e : (U.val * (U⁻¹).val) i l = (1 : Matrix (Fin M) (Fin M) (RamanujanSelberg.Ad k)) i l := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [mul_apply, one_apply] at e
  rw [Finset.sum_eq_single i (fun m _ hm => by rw [h m, if_neg (Ne.symm hm), zero_mul]) (by simp), h i,
    if_pos rfl, one_mul] at e
  exact e

theorem Um_apply_of_le_row (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) (i : Fin N) (hi : N - r ≤ i.val) (m : Fin N) :
    SliceUnipotentMatrix g N r b i m = if i = m then 1 else 0 := by
  simp only [SliceUnipotentMatrix, of_apply]
  by_cases e : i = m
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, dif_neg (fun h => h.2.2 hi)]

theorem uInvertiblePart_row (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    (i : Fin N) (hi : N - r ≤ i.val) (l : Fin N) :
    ((emb N r a * uB g N r b)⁻¹).val i l = if i = l then 1 else 0 := by
  apply row_inv
  intro m
  rw [Units.val_mul, mul_apply, emb_def, uB_eq_un_Um, unitOfMatrix_val _ (isUnit_Mb (by omega) _), unitOfMatrix_val _ (isUnit_sliceUnipotentMatrix _ _ _ _)]
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [Mb_apply_of_not_lt _ (fun c => by omega), if_neg (Ne.symm hl), zero_mul])
    (by simp), Mb_apply_of_not_lt _ (fun c => by omega), if_pos rfl, one_mul, Um_apply_of_le_row b i hi m]

theorem Y_top (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    (α : Fin r) (j : Fin N) :
    (emb N r a * uB g N r b).val ⟨α.val, by omega⟩ j = ∑ m : Fin r, a.val α m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ j := by
  rw [Units.val_mul, mul_apply, emb_def, uB_eq_un_Um, unitOfMatrix_val _ (isUnit_Mb (by omega) _), unitOfMatrix_val _ (isUnit_sliceUnipotentMatrix _ _ _ _)]
  rw [sum_low (r := r) (by omega) _ (fun l hl => by
    rw [Mb_apply_of_not_lt _ (fun c => by simp only at c; omega), if_neg (ne_of_val (by simp only; omega)), zero_mul])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Mb_apply_of_lt _ (by simp only; omega) (by simp only; omega)]

theorem last_rows (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    (α : Fin r) (j : Fin N) :
    (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb N r a * uB g N r b)).val ⟨N - r + α.val, by omega⟩ j =
      g.c (∑ m : Fin r, a.val α m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ j) := by
  set Y := emb N r a * uB g N r b with hY
  set M0 := (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) with hM0
  have hMM : M0 * M0 = 1 := by
    rw [hM0, ← Matrix.map_mul, blockSwapMatrix_sq hr, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu : IsUnit M0 := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hMM)
  have hi : N - r ≤ N - r + α.val := by omega
  unfold GlobalChoices.act
  rw [Units.val_mul, Units.val_mul, unitOfMatrix_val _ hu, Matrix.mul_assoc, mul_apply]
  rw [Finset.sum_eq_single ⟨N - r + α.val, by omega⟩ (fun l _ hl => by
    rw [uInvertiblePart_row hr a b _ hi l, if_neg (Ne.symm hl), zero_mul]) (by simp), uInvertiblePart_row hr a b _ hi, if_pos rfl, one_mul]
  rw [mul_apply]
  have htau : tau N r (N - r + α.val) = α.val := by unfold tau; split_ifs <;> omega
  rw [Finset.sum_eq_single ⟨α.val, by omega⟩ (fun l _ hl => by
    rw [hM0, map_apply, blockSwapMatrix_apply_eq_ite hr, if_neg (fun e => hl (Fin.ext (by rw [e]; exact htau))), map_zero, zero_mul])
    (by simp), hM0, map_apply, blockSwapMatrix_apply_eq_ite hr, if_pos (by simp only; exact htau.symm), map_one, one_mul]
  change g.c ((emb N r a * uB g N r b).val ⟨α.val, by omega⟩ j) = _
  rw [Y_top hr a b α j]

end ArtinGaloisProofs.SliceLevelBound
