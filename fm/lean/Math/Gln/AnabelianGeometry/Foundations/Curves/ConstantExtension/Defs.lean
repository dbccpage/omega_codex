import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.Defs

noncomputable section

namespace PadicSections
namespace G

open B

@[reducible] def constantExtensionAlgebra (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] :
    Algebra (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) :=
  (Subfield.inclusion (glCst_le ka K)).toAlgebra

def constantExtensionPlacesOver (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (HPlace ka K)) : letI := constantExtensionAlgebra ka K; Set (HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :=
  letI := constantExtensionAlgebra ka K
  {V | ∃ V₀ ∈ S, V.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V₀.1}

end G
end PadicSections

end
