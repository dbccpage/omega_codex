import Mathlib

universe u

namespace PadicSections
namespace Y

def IsAdicSeriesValue {O : Type u} [CommRing O] (π : O) (f : PowerSeries O) (a c : O) : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c - (PowerSeries.trunc N f).eval a ∈ Ideal.span {π ^ M}

def FormalResidueVanishing : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [CharZero O] (π w₁ : O),
    IsAdicComplete (Ideal.span {π}) O → w₁ ∈ Ideal.span {π} →
    ∀ (Th th K ep : PowerSeries O) (N : ℕ), PowerSeries.derivative (R := O) Th = th →
      K = (PowerSeries.X - PowerSeries.C w₁) ^ N * ep →
      (∀ i : ℕ, PowerSeries.coeff i (K - PowerSeries.X ^ N) ∈ Ideal.span {π}) →
      (∀ a : ℕ, 1 ≤ a →
        PowerSeries.coeff (a * N - 1) ((K - PowerSeries.X ^ N) ^ a * th) = 0) →
      ∀ c : O, IsAdicSeriesValue π Th w₁ c → (N : O) * (c - PowerSeries.constantCoeff Th) = 0

def DiscPrimitiveValues : Prop :=
  ∀ (O : Type u) [CommRing O] (π ε w₁ eζ : O) (n : ℕ) (e H h : PowerSeries O),
    ε * ε = 1 →
    (1 + PowerSeries.X) * PowerSeries.derivative (R := O) e = ε • e → PowerSeries.constantCoeff e = 1 →
    H + (ε * n) • ((1 + PowerSeries.X) * PowerSeries.derivative (R := O) H) =
      (ε * n) • ((1 + PowerSeries.X) * h) →
    let S : PowerSeries O := (1 + PowerSeries.X) ^ n - 1
    PowerSeries.derivative (R := O) (e * H.subst S) =
        e * h.subst S * ((n : PowerSeries O) * (1 + PowerSeries.X) ^ (n - 1)) ∧
      (IsAdicComplete (Ideal.span {π}) O → w₁ ∈ Ideal.span {π} → (1 + w₁) ^ n = 1 →
        IsAdicSeriesValue π e w₁ eζ → IsAdicSeriesValue π (e * H.subst S) w₁ (eζ * PowerSeries.constantCoeff H))

end Y
end PadicSections
