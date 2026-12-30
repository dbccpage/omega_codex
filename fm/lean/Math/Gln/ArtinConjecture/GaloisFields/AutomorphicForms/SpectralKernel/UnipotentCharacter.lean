import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.RightTranslation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)

section mat
variable {R : Type} [CommRing R] {r : ℕ}

theorem diag_mul {M N : Matrix (Fin r) (Fin r) R} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id) (i : Fin r) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

theorem sup_mul {M N : Matrix (Fin r) (Fin r) R} (hM : M.BlockTriangular id) (hN : N.BlockTriangular id) {i j : Fin r}
    (hij : i.val + 1 = j.val) : (M * N) i j = M i i * N i j + M i j * N j j := by
  rw [Matrix.mul_apply]
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  rw [Finset.sum_eq_add i j hne (fun l _ hl => ?_) (by simp) (by simp)]
  rcases lt_trichotomy l i with h | h | h
  · rw [hM h, zero_mul]
  · exact absurd h hl.1
  · have hlj : j < l := by
      have h2 : l.val ≠ j.val := fun e => hl.2 (Fin.ext e)
      rw [Fin.lt_def] at h ⊢; omega
    rw [hN hlj, mul_zero]
end mat

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def UTs : Subgroup (RamanujanSelberg.G k r) where
  carrier := {u | u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1}
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1,
    fun i => by rw [Units.val_mul, diag_mul ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨by rw [Units.val_one]; exact Matrix.blockTriangular_one, fun i => by simp⟩
  inv_mem' := fun {a} ha => by
    have hb : (a⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hb, fun i => ?_⟩
    have e : (a⁻¹).val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have := congrArg (fun M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) => M i i) e
    simp only [diag_mul hb ha.1, ha.2, mul_one, Matrix.one_apply_eq] at this
    exact this

theorem adelicUnipotent_eq_upperUnitriangular : AdelicUpperUnipotent k r = UTs := le_antisymm (Subgroup.closure_le _ |>.2 fun u hu => hu)
  (fun u hu => Subgroup.subset_closure hu)

theorem sd_mul {u v : RamanujanSelberg.G k r} (hu : u ∈ AdelicUpperUnipotent k r) (hv : v ∈ AdelicUpperUnipotent k r) :
    (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then (u * v).val i j else 0) =
      (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then u.val i j else 0) +
      ∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then v.val i j else 0 := by
  rw [adelicUnipotent_eq_upperUnitriangular] at hu hv
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [Units.val_mul, sup_mul hu.1 hv.1 h, hu.2, hv.2, one_mul, mul_one, add_comm]
  · exact (add_zero 0).symm

theorem chi_mul (Z : Fix k r) {u v : RamanujanSelberg.G k r} (hu : u ∈ AdelicUpperUnipotent k r) (hv : v ∈ AdelicUpperUnipotent k r) :
    Z.χ (u * v) = Z.χ u * Z.χ v := by
  unfold Fix.χ
  rw [sd_mul hu hv, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem character_eq_one_of_mem_rationalPoints (Z : Fix k r) {γ : RamanujanSelberg.G k r} (hγ : γ ∈ RationalGeneralLinear k r) : Z.χ γ = 1 := by
  obtain ⟨q, rfl⟩ := hγ
  unfold Fix.χ
  have e : (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then
      (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) q).val i j else 0) =
      algebraMap k (RamanujanSelberg.Ad k) (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then q.val i j else 0) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · exact (map_zero _).symm
  rw [e, Z.triv]; simp

theorem chi_norm (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖Z.χ u‖ = 1 := by
  unfold Fix.χ; exact Circle.norm_coe _

end ArtinGaloisProofs.SpectralMeasureRelations
