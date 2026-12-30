import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses

universe u

namespace PadicSections
namespace V

open B

def FixedClassDescent : Prop := ∀ (K k F₀ F : Type u) [Field K] [PerfectField K] [Field k]
  [IsAlgClosed k] [Field F₀] [Field F] [Algebra K k] [Algebra k F] [Algebra F₀ F] [Algebra K F₀]
  [Algebra K F] [IsScalarTower K k F] [IsScalarTower K F₀ F],
  IsAlgebraicConstantExtension K k F₀ F → IsFunField K F₀ → IsFunField k F →
  ∀ V₀ : HPlace K F₀, V₀.deg = 1 → ∀ c : Pic k F,
    (∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → Pic.push s c = c) →
    ∃ D : HDiv k F, (QuotientAddGroup.mk D : Pic k F) = c ∧
      ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → HDiv.push s D = D

end V
end PadicSections
