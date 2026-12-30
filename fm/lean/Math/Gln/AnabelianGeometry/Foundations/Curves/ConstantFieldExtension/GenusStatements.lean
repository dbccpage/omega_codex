import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def ConormExistsSameDegree : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl, B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m →
  ∀ D : B.HDiv ka K, ∃ D' : B.HDiv ka' K', (∀ y, D' y = D (bl y)) ∧ D'.deg = D.deg
def ConstantExtensionLinearIndependent : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl, B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m →
  ∀ (J : Type) (v : J → K), LinearIndependent ka v → LinearIndependent ka' fun j => algebraMap K K' (v j)
def ConormSectionsSpanned : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl, B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m →
  ∀ (D : B.HDiv ka K) (D' : B.HDiv ka' K'), (∀ y, D' y = D (bl y)) →
    B.LSp D' ≤ Submodule.span ka' (algebraMap K K' '' (B.LSp D : Set K))
def RiemannRochDimensionDrop : Prop := ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F], B.IsFunField k F →
  ∀ D E : B.HDiv k F, D ≤ E → FiniteDimensional k (B.LSp E) →
    FiniteDimensional k (B.LSp D) ∧ (Module.finrank k (B.LSp E) : ℤ) ≤ Module.finrank k (B.LSp D) + (E.deg - D.deg)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
