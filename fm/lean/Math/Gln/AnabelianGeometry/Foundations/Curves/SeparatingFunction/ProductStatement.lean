import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def MobiusProductTrichotomyIntegral : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁) (Y : Finset L)
    (β β' : k₁), β ∈ O → β' ∈ O → (∀ y ∈ Y, y ≠ algebraMap k₁ L β ∧ y ≠ algebraMap k₁ L β') →
    GrdNineDGoodI O Y β β' → ∀ V : ValuationSubring L, GrdNineDAdm O V →
    ((∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β) < 1) →
        mobiusRatioProduct Y β β' ≠ 0 ∧ V.valuation (mobiusRatioProduct Y β β')⁻¹ < 1) ∧
      ((¬ ∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β) < 1) → mobiusRatioProduct Y β β' ∈ V) ∧
      ((∃ y ∈ Y, V.valuation (y - algebraMap k₁ L β') < 1) → V.valuation (mobiusRatioProduct Y β β') < 1)

end G
end PadicSections
