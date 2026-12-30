import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def ConstExtPlaceOfResidueMap : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsFunField ka K →
    ∀ (V : HPlace ka K) (ψ : V.1 →+* closureConstantSubfield ka K),
      (∀ a : V.1, V.1.valuation (a : K) < 1 → ψ a = 0) →
      (∀ c : ka, ((ψ ⟨algebraMap ka K c, V.2.1 c⟩ : closureConstantSubfield ka K) : AlgebraicClosure K) =
        algebraMap ka (AlgebraicClosure K) c) →
      ∃ W : ValuationSubring (ConstantFieldCompositum₃ ka K), W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 ∧
        ∀ a : V.1, W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) a -
          ⟨((ψ a : closureConstantSubfield ka K) : AlgebraicClosure K), glCst_le ka K (ψ a).2⟩) < 1

def ConstExtUniformizer : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsFunField ka K →
    ∀ (V : HPlace ka K) (W : ValuationSubring (ConstantFieldCompositum₃ ka K)), W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 →
      ∀ t : K, IsUnif V t →
        W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) < 1 ∧
          ∀ x : ConstantFieldCompositum₃ ka K, W.valuation x < 1 → W.valuation x ≤ W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t)

end G
end PadicSections

end
