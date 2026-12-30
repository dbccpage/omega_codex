import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def DualCohomologyDimension : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ C : Set (HPlace k F), C.Finite → C.Nonempty →
    ∀ D : HDiv k F, 0 < D.deg →
      FiniteDimensional k (DualCohomologyQuotient k C D) ∧ (Module.finrank k (DualCohomologyQuotient k C D) : ℤ) = g - 1 + D.deg

end G
end PadicSections
