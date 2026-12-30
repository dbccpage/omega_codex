import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.AdaptedBases

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Module

noncomputable section

theorem exists_matrix_adapted_to_submodule {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] (h : ℕ)
    (Kk : Submodule R (Fin h → R))
    (htf : ∀ (c : R) (w : Fin h → R), c ≠ 0 → c • w ∈ Kk → w ∈ Kk) :
    ∃ (α : Matrix (Fin h) (Fin h) R) (s : Finset (Fin h)), IsUnit α.det ∧
      ∀ w : Fin h → R, α.mulVec w ∈ Kk ↔ ∀ l : Fin h, l ∉ s → w l = 0 := by
  classical
  obtain ⟨ι1, ι2, _, _, B, hB⟩ := exists_basis_adapted_to_submodule h Kk htf
  let e : (ι1 ⊕ ι2) ≃ Fin h := B.indexEquiv (Pi.basisFun R (Fin h))
  let v := B.reindex e
  refine ⟨Matrix.of fun i l => v l i, Finset.univ.filter (fun l => (e.symm l).isLeft), ?_,
    fun w => ?_⟩
  · have hd := (Pi.basisFun R (Fin h)).is_basis_iff_det.1 ⟨v.linearIndependent, v.span_eq⟩
    rw [Basis.det_apply] at hd
    convert hd using 2
    ext i l
    simp [Basis.toMatrix_apply]
  · have hv : (Matrix.of fun i l => v l i).mulVec w = ∑ l, w l • v l := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hr : ∀ j : ι1 ⊕ ι2, B.repr (∑ l, w l • v l) j = w (e j) := by
      intro j
      have h1 : v.repr (∑ l, w l • v l) (e j) = w (e j) := by
        rw [v.repr_sum_self]
      rw [← h1, Basis.repr_reindex_apply, Equiv.symm_apply_apply]
    rw [hv, hB]
    simp only [hr]
    constructor
    · intro H l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨i2, hi2⟩ : ∃ i2, e.symm l = Sum.inr i2 := by
        cases hx : e.symm l with
        | inl i1 => rw [hx] at hl; simp at hl
        | inr i2 => exact ⟨i2, rfl⟩
      have h2 := H i2
      rwa [← hi2, Equiv.apply_symm_apply] at h2
    · intro H i2
      apply H
      simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
