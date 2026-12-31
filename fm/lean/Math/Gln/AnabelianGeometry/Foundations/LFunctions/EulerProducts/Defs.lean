import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace EulerProductSignedSet

open PowerSeries

noncomputable section

variable {F : Type} [Field F]

def oneSubU (a : F) : (PowerSeries F)ˣ :=
  have h : IsUnit (1 - C a * X : PowerSeries F) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  h.unit

def euler (n : F →₀ ℤ) : (PowerSeries F)ˣ := n.prod (fun a m => (oneSubU a) ^ (-m))

def psum (n : F →₀ ℤ) (m : ℕ) : F := n.sum (fun a c => (c : F) * a ^ m)

def FirstPartProposition : Prop :=
  ∀ (F : Type) [Field F] (n : F →₀ ℤ),
    X * CompatibilityTheory.PowerSeries.derivative F (euler n : PowerSeries F) =
      (euler n : PowerSeries F) * PowerSeries.mk (fun m => if m = 0 then 0 else psum n m)

def SecondPartProposition : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    [Field F] [Algebra O F] (_ : Function.Injective (algebraMap O F)) (n : F →₀ ℤ),
    (∀ j, coeff j (euler n : PowerSeries F) ∈ Set.range (algebraMap O F)) →
    (∀ j, coeff j ((euler n)⁻¹ : (PowerSeries F)ˣ).1 ∈ Set.range (algebraMap O F)) →
    ∀ a ∈ n.support, IsIntegral O a

end

end EulerProductSignedSet
end G
end PadicSections
