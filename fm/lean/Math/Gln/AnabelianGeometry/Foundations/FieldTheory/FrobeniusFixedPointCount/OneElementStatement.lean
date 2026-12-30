import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

namespace PadicSections
namespace G

open Classical in
def QuadraticFixedCountPerElement : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (t₀ : F) (m : ℕ), 1 ≤ m → ∀ h : ShiftScaleGroup p F,
    QuadraticFixedPointCount p t₀ m h =
      (if Multiplicative.toAdd h.1 = 0 then p else 0) +
      (Fintype.card F - 1) * p *
        ((FrobeniusPowFixedRoots F m).filter (fun x =>
          x ≠ 0 ∧ FrobeniusOrbitNorm F m x = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ∧
          FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) +
              FrobeniusOrbitTrace F m (x ^ 2 + algebraMap F _ t₀ * x) ^ p =
            -(((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F))).card

end G
end PadicSections
