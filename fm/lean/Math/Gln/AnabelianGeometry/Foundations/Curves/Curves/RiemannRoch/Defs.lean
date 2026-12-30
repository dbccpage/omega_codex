import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace K

open B

def RiemannRochLargeDegree : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ D : HDiv k F, 2 * (g : ℤ) - 1 ≤ D.deg →
    (Module.finrank k (LSp D) : ℤ) = D.deg + 1 - g

def RiemannRochDimAddPlaceLe : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (D : HDiv k F) (P : HPlace k F),
    Module.finrank k (LSp (D + Finsupp.single P 1)) ≤ Module.finrank k (LSp D) + 1

end K
end PadicSections
