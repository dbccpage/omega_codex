import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Reindexing
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section dim
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {n : ℕ} {L : Type} [Field L]
  (f : AbstractLevelHeckeAlgebra D c n →+* L) (i : ℕ)

theorem mem_Zy_iff_evE_mem_cycP (x : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m i) → L) :
    x ∈ CyclesAtPoint₂ (f.comp (evN n)) C.rk C.d i ↔ evE f (fun m => C.rk m i) x ∈ baseChangedCycles C n (chS f) i := by
  simp only [CyclesAtPoint₂, LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_baseChangedCycles]
  rw [matrixAtPoint_eq_submatrix, ← reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m (i + 1)), LinearEquiv.map_eq_zero_iff]

theorem By_iff (x : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m i) → L) :
    x ∈ BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i ↔ evE f (fun m => C.rk m i) x ∈ baseChangedBoundaries C n (chS f) i := by
  cases i with
  | zero =>
    simp only [BoundariesAtPoint₂, baseChangedBoundaries, Submodule.mem_bot]
    exact (LinearEquiv.map_eq_zero_iff _).symm
  | succ i =>
    simp only [BoundariesAtPoint₂, baseChangedBoundaries, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨evE f (fun m => C.rk m i) z, ?_⟩
      rw [matrixAtPoint_eq_submatrix, reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m (i + 1))]
    · rintro ⟨u, hu⟩
      refine ⟨(evE f (fun m => C.rk m i)).symm u, ?_⟩
      apply (evE f (fun m => C.rk m (i + 1))).injective
      rw [matrixAtPoint_eq_submatrix, reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m (i + 1)), LinearEquiv.apply_symm_apply, hu]

theorem y_at (t : bT D c) : (f.comp (evN n)) t = f (t.at n) := rfl

theorem step_iff (t : bT D c) (x : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m i) → L) :
    (∃ k, ((matrixFamilyAtPoint (f.comp (evN n)) fun m => C.opT m (t.at m) i) - (f.comp (evN n)) t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈
        BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i) ↔
      ∃ k, ShiftedHeckePowMatrix C f i (t.at n) k *ᵥ evE f (fun m => C.rk m i) x ∈ baseChangedBoundaries C n (chS f) i := by
  refine exists_congr fun k => ?_
  rw [By_iff, matrixAtPoint_eq_submatrix, y_at, submatrix_sub_pow f (rk := fun m => C.rk m i),
    reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m i) (rk' := fun m => C.rk m i)]

theorem mem_eigencyclesAtPoint_iff_reindex (x : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m i) → L) :
    x ∈ GEy (f.comp (evN n)) C.rk C.d C.opT i ↔ evE f (fun m => C.rk m i) x ∈ GeneralisedEigenCycles C f i := by
  rw [mem_generalisedCycles_iff_forall_hecke]
  show (x ∈ CyclesAtPoint₂ (f.comp (evN n)) C.rk C.d i ∧ _) ↔ _
  rw [mem_Zy_iff_evE_mem_cycP]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h s
    have := (step_iff C f i (show ∀ m, AbstractLevelHeckeAlgebra D c m from Pi.single n s) x).1 (h _)
    simpa [bT.at] using this
  · intro h t
    exact (step_iff C f i t x).2 (h (t.at n))

theorem dimH2_eq_finrank_sub_finrank_boundaries : C.dimH2 (f.comp (evN n)) i =
    Module.finrank L (GeneralisedEigenCycles C f i) - Module.finrank L (baseChangedBoundaries C n (chS f) i) := by
  unfold Cx.dimH2
  have hG : GEy (f.comp (evN n)) C.rk C.d C.opT i =
      ((GeneralisedEigenCycles C f i).comap (evE f (fun m => C.rk m i)).toLinearMap : Set _) :=
    Set.ext fun x => mem_eigencyclesAtPoint_iff_reindex C f i x
  have hB : BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i = (baseChangedBoundaries C n (chS f) i).comap (evE f (fun m => C.rk m i)).toLinearMap :=
    Submodule.ext fun x => By_iff C f i x
  rw [hG, Submodule.span_eq, hB, Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
end dim
end ArtinGaloisProofs.cmpin
