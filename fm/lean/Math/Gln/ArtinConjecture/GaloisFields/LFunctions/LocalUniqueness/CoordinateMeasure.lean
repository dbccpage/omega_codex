import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.InertExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.InertUnfolding₂

section tf
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r M : ℕ}

abbrev BlockRowCoordinates (x : LocalCorrespondence.LF) (n r M : ℕ) : Type :=
  (Fin M × Fin r → x.K) × ((Fin r → x.K) × (Fin r × Fin (n - r - 1) → x.K))

abbrev blockCoordinateMeasure (n r M : ℕ) : Measure (BlockRowCoordinates x n r M) :=
  (mu D (Fin M × Fin r)).prod ((mu D (Fin r)).prod (mu D (Fin r × Fin (n - r - 1))))

def blockCoordinateAssemble (h : n = r + (M + r)) (hM : 0 < M) (w : BlockRowCoordinates x n r M) : QL.OffBlockIndex n r → x.K :=
  fun p => Sum.elim w.1 (Sum.elim w.2.1 w.2.2) ((middleRightTopRightIndex h hM).symm p)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem blockCoordinateAssemble_mp (h : n = r + (M + r)) (hM : 0 < M) :
    ∃ E : BlockRowCoordinates x n r M ≃ᵐ (QL.OffBlockIndex n r → x.K), MeasurePreserving E (blockCoordinateMeasure D n r M) (mu D (QL.OffBlockIndex n r)) ∧
      ⇑E = blockCoordinateAssemble h hM := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let E1 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ (Fin r × Fin (n - r - 1)) => x.K)).symm
  let E2 := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin M × Fin r) ⊕ (Fin r ⊕ (Fin r × Fin (n - r - 1))) => x.K)).symm
  let E := ((MeasurableEquiv.refl (Fin M × Fin r → x.K)).prodCongr E1).trans
    (E2.trans (MeasurableEquiv.piCongrLeft (fun _ : QL.OffBlockIndex n r => x.K) (middleRightTopRightIndex h hM)))
  have h1 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ (Fin r × Fin (n - r - 1)) => D.dx)).symm
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin M × Fin r) ⊕ (Fin r ⊕ (Fin r × Fin (n - r - 1))) => D.dx)).symm
  have hE1 := (MeasurePreserving.id (mu D (Fin M × Fin r))).prod h1
  have h3 := measurePreserving_piCongrLeft (fun _ : QL.OffBlockIndex n r => D.dx) (middleRightTopRightIndex h hM)
  refine ⟨E, h3.comp (h2.comp hE1), ?_⟩
  funext w p
  obtain ⟨q, rfl⟩ := (middleRightTopRightIndex h hM).surjective p
  show MeasurableEquiv.piCongrLeft (fun _ : QL.OffBlockIndex n r => x.K) (middleRightTopRightIndex h hM) (E2 (w.1, E1 w.2)) (middleRightTopRightIndex h hM q) =
    Sum.elim w.1 (Sum.elim w.2.1 w.2.2) ((middleRightTopRightIndex h hM).symm (middleRightTopRightIndex h hM q))
  rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  rcases q with q | q | q <;> rfl

def mvX (P : x.G r) : (Fin r → x.K) ≃ₜ (Fin r → x.K) where
  toFun z := P.val *ᵥ z
  invFun z := (P⁻¹).val *ᵥ z
  left_inv z := by simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv z := by simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def CellCoordinateAction (P : x.G r) : BlockRowCoordinates x n r M → BlockRowCoordinates x n r M :=
  Prod.map id (Prod.map (fun z : Fin r → x.K => P.val *ᵥ z)
    (fun (Z : Fin r × Fin (n - r - 1) → x.K) (q : Fin r × Fin (n - r - 1)) => (P.val *ᵥ fun i => Z (i, q.2)) q.1))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem measurePreserving_Tc (P : x.G r) (hP : ‖P.val.det‖ = 1) :
    MeasurePreserving (CellCoordinateAction (n := n) (M := M) P) (blockCoordinateMeasure D n r M) (blockCoordinateMeasure D n r M) ∧
      MeasurableEmbedding (CellCoordinateAction (n := n) (M := M) P) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have hr := rows_mp D (Fin (n - r - 1)) P 0
  have e2 : MeasurableEmbedding (fun (Z : Fin r × Fin (n - r - 1) → x.K) (q : Fin r × Fin (n - r - 1)) =>
      (P.val *ᵥ fun i => Z (i, q.2)) q.1) := by
    convert hr.2 using 1; funext Z q; simp
  refine ⟨(MeasurePreserving.id _).prod ((mv_mp D P hP).prod (measurePreserving_mulVec_of_norm_det_eq_one D _ P hP)), ?_⟩
  exact MeasurableEmbedding.id.prodMap ((mvX P).toMeasurableEquiv.measurableEmbedding.prodMap e2)

def OuterTopRowAction (P : x.G r) (hrn : r + r < n) (bF : QL.OffBlockIndex n r → x.K) : QL.OffBlockIndex n r → x.K := fun q =>
  if hi : q.1.1.val < r then ∑ a : Fin r, P.val ⟨q.1.1.val, hi⟩ a *
    bF ⟨(⟨a.val, by omega⟩, q.1.2), by
      have h2 : ¬ q.1.2.val < r := q.2.2.1
      exact ⟨Fin.lt_def.2 (show a.val < q.1.2.val by omega), h2, show ¬ n - r ≤ a.val by omega,
        show ¬ (r ≤ a.val ∧ q.1.2.val < n - r) by omega⟩⟩
  else bF q

end tf

section tf2
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r M : ℕ}

theorem blockCoordinateAssemble_at (h : n = r + (M + r)) (hM : 0 < M) (w : BlockRowCoordinates x n r M) (q) :
    blockCoordinateAssemble h hM w (middleRightTopRightIndex h hM q) = Sum.elim w.1 (Sum.elim w.2.1 w.2.2) q := by
  simp [blockCoordinateAssemble]

theorem Tf_blockCoordinateAssemble (h : n = r + (M + r)) (hM : 0 < M) (hrn : r + r < n) (P : x.G r) (w : BlockRowCoordinates x n r M) :
    OuterTopRowAction P hrn (blockCoordinateAssemble h hM w) = blockCoordinateAssemble h hM (CellCoordinateAction P w) := by
  funext p
  obtain ⟨q, rfl⟩ := (middleRightTopRightIndex h hM).surjective p
  rcases q with ⟨a, b⟩ | i | ⟨i, c⟩
  · have : ¬ ((middleRightTopRightIndex h hM) (Sum.inl (a, b))).1.1.val < r := by show ¬ r + a.val < r; omega
    rw [OuterTopRowAction, dif_neg this, blockCoordinateAssemble_at, blockCoordinateAssemble_at]
    rfl
  · have : ((middleRightTopRightIndex h hM) (Sum.inr (Sum.inl i))).1.1.val < r := i.isLt
    rw [OuterTopRowAction, dif_pos this]
    show ∑ a : Fin r, P.val i a * blockCoordinateAssemble h hM w (middleRightTopRightIndex h hM (Sum.inr (Sum.inl a))) = _
    simp only [blockCoordinateAssemble_at, Sum.elim_inr, Sum.elim_inl, CellCoordinateAction, Prod.map, Matrix.mulVec, dotProduct]
  · have : ((middleRightTopRightIndex h hM) (Sum.inr (Sum.inr (i, c)))).1.1.val < r := i.isLt
    rw [OuterTopRowAction, dif_pos this]
    show ∑ a : Fin r, P.val i a * blockCoordinateAssemble h hM w (middleRightTopRightIndex h hM (Sum.inr (Sum.inr (a, c)))) = _
    simp only [blockCoordinateAssemble_at, Sum.elim_inr, Sum.elim_inl, CellCoordinateAction, Prod.map, Matrix.mulVec, dotProduct]

theorem measurePreserving_and_measurableEmbedding_Tf (h : n = r + (M + r)) (hM : 0 < M) (hrn : r + r < n) (P : x.G r) (hP : ‖P.val.det‖ = 1) :
    MeasurePreserving (OuterTopRowAction P hrn) (mu D (QL.OffBlockIndex n r)) (mu D (QL.OffBlockIndex n r)) ∧ MeasurableEmbedding (OuterTopRowAction P hrn) := by
  obtain ⟨E, hE, hEc⟩ := blockCoordinateAssemble_mp D h hM
  have hT := measurePreserving_Tc (n := n) (M := M) D P hP
  have e : OuterTopRowAction P hrn = E ∘ CellCoordinateAction P ∘ E.symm := by
    funext bF
    have := Tf_blockCoordinateAssemble h hM hrn P (E.symm bF)
    rw [← hEc] at this
    simpa using this
  rw [e]
  exact ⟨hE.comp (hT.1.comp hE.symm), E.measurableEmbedding.comp (hT.2.comp E.symm.measurableEmbedding)⟩

end tf2

end ArtinGaloisProofs.LocalDataUniqueness
