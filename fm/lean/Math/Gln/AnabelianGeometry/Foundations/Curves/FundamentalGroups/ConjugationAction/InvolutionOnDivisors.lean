import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def InvolutionNegatesDegreeZeroClasses : Prop :=
  ∀ (Om F : Type u) [Field Om] [IsAlgClosed Om] [Field F] [Algebra Om F] (f : Om[X]) (g : ℕ)
    (C : KCurve Om F f), KSmooth f g → ∀ ι : B.ConstantPreservingAut₃ Om F,
    (∀ c : Om, ι.σ (algebraMap Om F c) = algebraMap Om F c) → ι.σ C.x = C.x →
    ι.σ C.y = -C.y → ∀ D ∈ B.DegreeZeroDivisors Om F, D + B.HDiv.push ι D ∈ B.Prin Om F

end K
end PadicSections

end
