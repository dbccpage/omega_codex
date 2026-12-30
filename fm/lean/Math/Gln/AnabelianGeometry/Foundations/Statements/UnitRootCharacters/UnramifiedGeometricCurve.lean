import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def CzU : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c g pi => B.IsGenus k L g ∧ (∀ x, B.IsUnif x (algebraMap K L (pi (c.bl x) : K))) ∧ (∀ v, {x | c.bl x = v}.ncard = v.deg) ∧
  (∀ x y, c.bl x = c.bl y ↔ ∃ n : ℕ, c.fr^[n] x = y) ∧ ∀ (D : B.HDiv ka K) (D' : B.HDiv k L), (∀ x, D' x = D (c.bl x)) →
    B.LSp D' = Submodule.span k (algebraMap K L '' (B.LSp D : Set K))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
