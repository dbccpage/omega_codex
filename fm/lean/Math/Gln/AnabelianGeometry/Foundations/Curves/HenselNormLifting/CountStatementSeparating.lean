import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def NormLiftZeroCountSeparating : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (hall : AllDegOne E F) (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (t : F), t ∈ G.A →
    FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F →
    Algebra.IsSeparable (IntermediateField.adjoin E ({t} : Set F)) F →
    Transcendental (IsLocalRing.ResidueField O) (G.red t) →
    FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb →
    Algebra.IsSeparable
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb →
    Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
      Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb →
    ∀ (n g : ℕ) (W : Fin g → HPlace (IsLocalRing.ResidueField O) Fb)
      (ta : Fin g → IsLocalRing.ResidueField O) (G0 : HDiv E F) (f : F) (a : Fin g → O),
      Function.Injective ta →
      (∀ i, IsUnif (W i) (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i))) →
      (∀ V : HPlace E F, t ∉ V.1 → G.red t ∉ (G.redPt2 h V (hall V)).1) →
      (∀ V : HPlace E F, t ∈ V.1 → G0 V ≠ 0 → ∀ i,
        ¬ (G.redPt2 h V (hall V)).1.valuation
          (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i)) < 1) →
      HDiv.deg G0 = n * g →
      f ∈ G.A → f ∈ LSp G0 →
      IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f)
        (n • ∑ i, Finsupp.single (W i) (1 : ℤ) - G.redDiv2 h G0) →
      (∀ i, IsLocalRing.residue O (a i) = ta i) →
      (∀ i, ∃ q : Polynomial E,
        ((Algebra.norm (IntermediateField.adjoin E ({t} : Set F)) f : _) : F) =
          Polynomial.eval₂ (algebraMap E F) t
            ((Polynomial.X - Polynomial.C ((a i : O) : E)) ^ n * q)) →
      ∃ P : Fin g → HPlace E F, (∀ i, G.redPt2 h (P i) (hall (P i)) = W i) ∧
        IsDivOf E F f (n • ∑ i, Finsupp.single (P i) (1 : ℤ) - G0)

end G
end PadicSections
