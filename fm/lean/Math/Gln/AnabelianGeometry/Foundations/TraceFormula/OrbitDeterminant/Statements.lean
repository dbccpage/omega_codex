import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def CyclicWeightedShiftCharpoly : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n → ∀ (w : Fin n → k)
    (A : (Fin n → k) →ₗ[k] (Fin n → k)), (∀ v j, A v j = w j * v (finRotate n j)) →
    LinearMap.charpoly A = Polynomial.X ^ n - Polynomial.C (∏ j, w j)

def OrbitKernelInducedMap : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → 0 < D.deg → ∀ (P : HPlace k F) (n : ℕ),
      GrdIsOrb s S P n →
      ∀ [FiniteDimensional k (DualCohomologyQuotient k C (D + grdOrb s P n))]
        (A : DualCohomologyQuotient k C (D + grdOrb s P n) →ₗ[k] DualCohomologyQuotient k C (D + grdOrb s P n)),
        (∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f)) →
        ∀ hW : (riemannRochAddLocalSubmodule k C (-D)).map (riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).mkQ ≤
            ((riemannRochAddLocalSubmodule k C (-D)).map (riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).mkQ).comap A,
        LinearMap.charpoly (A.restrict hW) = Polynomial.X ^ n - Polynomial.C (grdOrbC s P n H)

end G
end PadicSections
