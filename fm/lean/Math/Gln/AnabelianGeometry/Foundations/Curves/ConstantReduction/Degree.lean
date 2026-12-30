import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DimensionCount
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfSections
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.DimensionBounds
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.PoleOrderBasis
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_eq_sum_of_forall_deg_eq_one (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) (D : B.HDiv ka K) :
    D.deg = D.sum fun _ n => n := by
  simp only [B.HDiv.deg, hdeg, Nat.cast_one, mul_one]

theorem deg_add_of_forall_deg_eq_one (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) (D D' : B.HDiv ka K) :
    (D + D').deg = D.deg + D'.deg := by
  rw [deg_eq_sum_of_forall_deg_eq_one hdeg, deg_eq_sum_of_forall_deg_eq_one hdeg, deg_eq_sum_of_forall_deg_eq_one hdeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem deg_single_of_forall_deg_eq_one₂ (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) (V : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single V n : B.HDiv ka K) = n := by
  rw [deg_eq_sum_of_forall_deg_eq_one hdeg]
  exact Finsupp.sum_single_index rfl

end

theorem deg_mapDomain_of_forall_deg_eq_one {ka K kb M : Type} [Field ka] [Field K] [Algebra ka K] [Field kb] [Field M]
    [Algebra kb M] (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) (hdeg' : ∀ V : B.HPlace kb M, V.deg = 1)
    (rp : B.HPlace ka K → B.HPlace kb M) (D : B.HDiv ka K) :
    B.HDiv.deg (Finsupp.mapDomain rp D : B.HDiv kb M) = D.deg := by
  rw [deg_eq_sum_of_forall_deg_eq_one hdeg, deg_eq_sum_of_forall_deg_eq_one hdeg']
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
