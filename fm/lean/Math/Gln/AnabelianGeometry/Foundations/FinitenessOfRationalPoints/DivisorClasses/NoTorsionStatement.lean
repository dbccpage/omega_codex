import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

universe u

namespace PadicSections
namespace B

def LemmaB (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) : Prop :=
  ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 →
    ∀ n : ℕ, 1 ≤ n →
      n • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∉ Prin K' FY

end B
end PadicSections
