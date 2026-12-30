import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements

universe u

namespace PadicSections
namespace Y

def PrimitiveVanishingDVR : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (π w₁ : O),
    Irreducible π → IsAdicComplete (Ideal.span {π}) O → w₁ ∈ Ideal.span {π} →
    ∀ (Th th K ep : PowerSeries O) (N : ℕ), PowerSeries.derivative (R := O) Th = th →
      K = (PowerSeries.X - PowerSeries.C w₁) ^ N * ep →
      (∀ i : ℕ, PowerSeries.coeff i (K - PowerSeries.X ^ N) ∈ Ideal.span {π}) →
      (∀ a : ℕ, 1 ≤ a →
        PowerSeries.coeff (a * N - 1) ((K - PowerSeries.X ^ N) ^ a * th) = 0) →
      ∀ c : O, IsAdicSeriesValue π Th w₁ c → (N : O) * (c - PowerSeries.constantCoeff Th) = 0

def DVRAdicCompleteOfMemMaximal : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (π c : O),
    Irreducible π → IsAdicComplete (Ideal.span {π}) O → c ≠ 0 → c ∈ Ideal.span {π} →
    IsAdicComplete (Ideal.span {c}) O

def ConstantCoeffSubst : Prop :=
  ∀ (O : Type u) [CommRing O] (H S : PowerSeries O), PowerSeries.constantCoeff S = 0 →
    PowerSeries.constantCoeff (H.subst S) = PowerSeries.constantCoeff H

def UnitCongruenceContradictionDVR : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (π c h₀ H₀ eζ : O) (N : ℕ), Irreducible π → 1 ≤ N → c ≠ 0 → c ∈ Ideal.span {π} →
    IsUnit h₀ → H₀ - c * h₀ ∈ Ideal.span {c ^ 2} → eζ ≠ 1 → (N : O) * (eζ * H₀ - H₀) ≠ 0

end Y
end PadicSections
