import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteFormEntries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalHecke

theorem main : HermiteFormTriangularDet → HermiteFormMatrixEntries := by
  intro h0 n m C hC
  refine ⟨rfl, fun A _ hm => ?_⟩
  have hu : IsUnit (cst A C) := by
    rw [Matrix.isUnit_iff_isUnit_det, ((h0 n m C hC).1 A).2]; exact hm
  rw [natMatrixToGL, dif_pos hu]; rfl

end GeneralLinearForms.Proofs₂.HermiteFormEntries
