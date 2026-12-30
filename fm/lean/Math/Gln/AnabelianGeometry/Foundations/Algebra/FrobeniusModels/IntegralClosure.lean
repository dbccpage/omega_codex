import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open KummerReductionSourceData

def IC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb →
    ((Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Subalgebra k K) : Set K) =
      {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ, z = (o : K) / LinearFactorProduct₃ y Fs ^ m}

end WittFunctionFieldModel
end G
end PadicSections
