import Mathlib

universe u

namespace PadicSections
namespace Y

def IntegralPrimitiveExists : Prop :=
  ∀ (R : Type u) [CommRing R] (c : R), IsAdicComplete (Ideal.span {c}) R →
    ∀ h : PowerSeries R, ∃ H : PowerSeries R,
      H + c • ((1 + PowerSeries.X) * PowerSeries.derivative (R := R) H) =
        c • ((1 + PowerSeries.X) * h) ∧
      PowerSeries.constantCoeff H - c * PowerSeries.constantCoeff h ∈ Ideal.span {c ^ 2}

end Y
end PadicSections
