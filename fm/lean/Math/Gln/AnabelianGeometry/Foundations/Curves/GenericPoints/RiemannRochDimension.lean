import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.LevelClasses

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem finrank_riemannRochSpace_mapDomain (hF : IsConstantCompositum k L κ F) (up : B.HPlace k L → B.HPlace κ F)
    (hup : ∀ y, (up y).1.comap (algebraMap L F) = y.1) (D : B.HDiv k L)
    (hD : FiniteDimensional k (B.LSp D)) :
    Module.finrank κ (B.LSp (D.mapDomain up)) = Module.finrank k (B.LSp D) := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  exact ((finrank_and_genus_eq_of_constant_extension (k1 := k) (KK := κ) (F1 := L) (F := F) (isModel_of_isConstantCompositum hF) up hup).1 D hD).2

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
