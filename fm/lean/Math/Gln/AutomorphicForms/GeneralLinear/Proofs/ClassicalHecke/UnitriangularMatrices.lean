import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeUnitriangularMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

variable {A : Type} [CommRing A] {n : ℕ}

theorem diag_mul (u w : Matrix (Fin n) (Fin n) A) (hu : BlockTriangular u id) (hw : BlockTriangular w id) (a : Fin n) :
    (u * w) a a = u a a * w a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ a) h)
  rcases lt_or_gt_of_ne hc with h | h
  · rw [hu (show id c < id a from h), zero_mul]
  · rw [hw (show id a < id c from h), mul_zero]

theorem main : St_uni := by
  intro A _ n u hu
  have tu : BlockTriangular u id := fun a b h => hu.1 a b h
  have hdet : u.det = 1 := by
    rw [det_of_upperTriangular tu]
    exact Finset.prod_eq_one fun a _ => hu.2 a
  refine ⟨hdet, fun w hw => ?_, u⁻¹, ?_, ?_, ?_⟩
  · have tw : BlockTriangular w id := fun a b h => hw.1 a b h
    refine ⟨fun a b h => (tu.mul tw) h, fun a => ?_⟩
    rw [diag_mul u w tu tw, hu.2, hw.2, one_mul]
  · have hun : IsUnit u.det := by rw [hdet]; exact isUnit_one
    letI := invertibleOfIsUnitDet u hun
    have ti : BlockTriangular u⁻¹ id := blockTriangular_inv_of_blockTriangular tu
    refine ⟨fun a b h => ti h, fun a => ?_⟩
    have := diag_mul u u⁻¹ tu ti a
    rw [Matrix.mul_nonsing_inv u hun, hu.2, one_mul, Matrix.one_apply_eq] at this
    exact this.symm
  · exact Matrix.nonsing_inv_mul u (by rw [hdet]; exact isUnit_one)
  · exact Matrix.mul_nonsing_inv u (by rw [hdet]; exact isUnit_one)

end GeneralLinearForms.Proofs₂.HeckeUnitriangularMatrices
