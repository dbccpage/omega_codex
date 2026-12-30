import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GenusPlacesStatements

noncomputable section

namespace PadicSections
namespace G

open B

def ConstExtPlaceOverUnramified : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsFunField ka K →
    ∀ V : HPlace ka K, (letI := constantExtensionAlgebra ka K;
      (∃ W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K), W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1) ∧
      ∀ t : K, IsUnif V t → ∀ W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K),
        W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1 → IsUnif W (algebraMap K (ConstantFieldCompositum₃ ka K) t))

end G
end PadicSections

end
