import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.MatrixCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

theorem mid_middleEntries (u : AdelicUpperUnipotent k (N - 2 * r)) : mid N r (middleEntries N r u) = u := by
  apply Subtype.ext
  apply Units.ext
  have ht := blockTriangular_and_diag_eq_one_of_unipotent u.2
  simp only [mid]
  rw [yfull_val]
  ext a b
  simp only [yM, of_apply, R, middleEntries]
  by_cases e : a = b
  · subst e; rw [if_pos rfl, ht.2]
  · rw [if_neg e]
    split_ifs with h1 h2
    · simp only [Nat.add_sub_cancel, Fin.eta]
    · exact (h2 ⟨Nat.zero_le _, by omega⟩).elim
    · have hba : b < a := lt_of_le_of_ne (not_lt.1 fun z => h1 ⟨z, by omega, by omega⟩) (Ne.symm e)
      exact (ht.1 hba).symm

theorem middleEntries_mid (c1 : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) : middleEntries N r (mid N r c1) = c1 := by
  funext p
  obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := p
  have h1' : i.val < j.val := h1
  have h2' : r ≤ i.val := h2
  have h3' : j.val < N - r := h3
  simp only [middleEntries, mid]
  rw [yfull_val]
  simp only [yM, of_apply, R]
  rw [if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega)]
  split_ifs with a1 a2
  · congr 1
    exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  · exfalso; exact a2 ⟨Nat.zero_le _, by simp; omega⟩
  · exfalso; exact a1 ⟨by simp only [Fin.lt_def]; omega, by simp, by simp; omega⟩

theorem mid_inj {c1 c1' : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k} (h : mid N r c1 = mid N r c1') : c1 = c1' := by
  rw [← middleEntries_mid c1, h, middleEntries_mid]

theorem mid_co {q : RamanujanSelberg.G k (N - 2 * r)} (hq : q ∈ AdelicUpperUnipotent k (N - 2 * r)) (c : YCo k N r) :
    mid N r (co N r (iM N r (q : Matrix _ _ (RamanujanSelberg.Ad k)) * yM N r c)).1 = ⟨q, hq⟩ * mid N r c.1 := by
  apply Subtype.ext
  apply Units.ext
  simp only [mid, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mk]
  rw [yfull_val, yfull_val, ← middleBlock_sliceMatrix, ← middleBlock_sliceMatrix, sliceMatrix_coords_of_shape (shape_mul (blockTriangular_and_diag_eq_one_of_unipotent hq).1 (blockTriangular_and_diag_eq_one_of_unipotent hq).2 (YSh_yM c)),
    blk_iM_mul]

def OuterCoordinateShear (N r : ℕ) (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)) (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :
    QL.OffBlockIndex N r → RamanujanSelberg.Ad k :=
  (co N r (iM N r q * yM N r (0, z))).2

theorem yM_apply_eq_of_not_middle (c1 c1' : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (i j : Fin N)
    (h : ¬ (r ≤ i.val ∧ j.val < N - r)) : yM N r (c1, z) i j = yM N r (c1', z) i j := by
  simp only [yM, of_apply]
  split_ifs <;> rfl

theorem Sh_co (q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)) (c1 : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k)
    (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : (co N r (iM N r q * yM N r (c1, z))).2 = OuterCoordinateShear N r q z := by
  funext p
  obtain ⟨⟨i, j⟩, h1, h2, h3, h4⟩ := p
  simp only [co, OuterCoordinateShear]
  by_cases hi : r ≤ i.val ∧ i.val < N - r
  · rw [row_mid _ _ _ _ hi, row_mid _ _ _ _ hi]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [yM_apply_eq_of_not_middle c1 0 z]
    intro w
    exact h4 ⟨hi.1, w.2⟩
  · rw [row_out _ _ _ _ hi, row_out _ _ _ _ hi]
    exact yM_apply_eq_of_not_middle c1 0 z _ _ h4

theorem Sh_mul (q q' : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)) (hq' : q'.BlockTriangular id)
    (hd' : ∀ a, q' a a = 1) (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : OuterCoordinateShear N r q (OuterCoordinateShear N r q' z) = OuterCoordinateShear N r (q * q') z := by
  rw [← Sh_co q (co N r (iM N r q' * yM N r (0, z))).1 (OuterCoordinateShear N r q' z)]
  have e : ((co N r (iM N r q' * yM N r (0, z))).1, OuterCoordinateShear N r q' z) = co N r (iM N r q' * yM N r (0, z)) := rfl
  rw [e, sliceMatrix_coords_of_shape (shape_mul hq' hd' (YSh_yM _)), ← Matrix.mul_assoc, iM_mul]
  rfl

theorem Sh_one (z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : OuterCoordinateShear N r 1 z = z := by
  simp only [OuterCoordinateShear, iM_one, Matrix.one_mul, fibrationCoords_sliceMatrix]

theorem yM_apply_eq_of_row_eq (c1 : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) (b b' : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) (l j : Fin N)
    (h : ∀ p : QL.OffBlockIndex N r, p.1.1 = l → b p = b' p) : yM N r (c1, b) l j = yM N r (c1, b') l j := by
  simp only [yM, of_apply]
  split_ifs <;> first | rfl | exact h _ rfl

theorem Sh_shear {q : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)} (hq : q.BlockTriangular id)
    (hd : ∀ a, q a a = 1) (p : QL.OffBlockIndex N r) (b b' : QL.OffBlockIndex N r → RamanujanSelberg.Ad k)
    (h : ∀ p' : QL.OffBlockIndex N r, p.1.1.val < p'.1.1.val → b p' = b' p') : OuterCoordinateShear N r q b p - b p = OuterCoordinateShear N r q b' p - b' p := by
  have e : ∀ z : QL.OffBlockIndex N r → RamanujanSelberg.Ad k,
      OuterCoordinateShear N r q z p - z p = ∑ l, (iM N r q - 1) p.1.1 l * yM N r (0, z) l p.1.2 := by
    intro z
    have hz : z p = yM N r (0, z) p.1.1 p.1.2 := by
      have := congrFun (congrArg Prod.snd (fibrationCoords_sliceMatrix (k := k) (N := N) (r := r) (0, z))) p
      exact this.symm
    rw [hz, ← Matrix.mul_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    rfl
  rw [e, e]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : (iM N r q - 1) p.1.1 l = 0
  · rw [hz, zero_mul, zero_mul]
  · have hlt : p.1.1.val < l.val := by
      by_contra hle
      apply hz
      simp only [Matrix.sub_apply, iM, of_apply, Matrix.one_apply]
      by_cases e2 : p.1.1 = l
      · subst e2
        split_ifs <;> simp_all
      · rw [if_neg e2]
        split_ifs with a
        · rw [hq (show (⟨l.val - r, by omega⟩ : Fin (N - 2 * r)) < ⟨p.1.1.val - r, by omega⟩ by
            show l.val - r < p.1.1.val - r
            have : l.val ≠ p.1.1.val := fun z => e2 (Fin.ext z.symm)
            omega)]
          simp
        · simp
    rw [yM_apply_eq_of_row_eq 0 b b' l _ (fun p' hp' => h p' (by rw [hp']; exact hlt))]

end ArtinGaloisProofs.UnipotentBlockFibration
