import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def PlaceStabilizerIsOpen : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F),
      SetDat k K Om F s Q act eta xP cP →
    ∀ W : HPlace Om F, ∃ S : Finset Om, ∀ σ : Om ≃ₐ[K] Om, (∀ x ∈ S, σ x = x) →
      HPlace.push (act σ) W = W

end FrobeniusTraceConstantExtension
end G
end PadicSections
