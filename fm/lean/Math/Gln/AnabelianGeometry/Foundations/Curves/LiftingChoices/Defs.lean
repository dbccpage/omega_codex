import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def ResidueFieldLiftingData (k Fb : Type) [Field k] [Field Fb] [Algebra k Fb] (γ l : ℕ) (gb : Fb)
    (Db : HDiv k Fb) (m N s : ℕ) (W' : Fin m → HPlace k Fb) (tb : Fb) (Zt : HDiv k Fb)
    (W : Fin γ → HPlace k Fb) (ta : Fin γ → k) (Bb : HDiv k Fb) (ψb : Fb)
    (fb : Fin (s + 1) → Fb) : Prop :=
  s + γ = l * γ ∧ 2 * γ + 1 ≤ m ∧ ¬ (ringChar k ∣ m) ∧ 2 * γ + l * γ ≤ N * m ∧
  Function.Injective W' ∧
  IsDivOf k Fb tb (Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ)) ∧ (∀ V, 0 ≤ Zt V) ∧
  (∀ j, Zt (W' j) = 0) ∧
  Function.Injective ta ∧ (∀ i, IsUnif (W i) (tb - algebraMap k Fb (ta i))) ∧
  Module.finrank k (LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) = 1 ∧
  ψb ≠ 0 ∧
  IsDivOf k Fb ψb (Bb - (N • ∑ j, Finsupp.single (W' j) (1 : ℤ) -
    l • ∑ i, Finsupp.single (W i) (1 : ℤ) + Db)) ∧
  (∀ V, 0 ≤ Bb V) ∧
  (∀ i (V : HPlace k Fb), V.1.valuation (tb - algebraMap k Fb (ta i)) < 1 → Bb V = 0) ∧
  LinearIndependent k fb ∧
  (∀ r, fb r ∈ LSp (N • ∑ j, Finsupp.single (W' j) (1 : ℤ) - Bb)) ∧
  IsDivOf k Fb (fb 0) (l • ∑ i, Finsupp.single (W i) (1 : ℤ) -
    (N • ∑ j, Finsupp.single (W' j) (1 : ℤ) - Bb)) ∧
  Module.finrank k (LSp (N • ∑ j, Finsupp.single (W' j) (1 : ℤ) - Bb)) = s + 1

def ResidueFieldLiftingChoices : Prop :=
  ∀ (k Fb : Type) [Field k] [IsAlgClosed k] [Field Fb] [Algebra k Fb], IsFunField k Fb →
    ∀ γ : ℕ, IsGenus k Fb γ → ∀ l : ℕ, 2 ≤ l → (l : k) ≠ 0 →
    ∀ (gb : Fb) (Db : HDiv k Fb), gb ≠ 0 → IsDivOf k Fb gb Db →
    ∃ (m N s : ℕ) (W' : Fin m → HPlace k Fb) (tb : Fb) (Zt : HDiv k Fb)
      (W : Fin γ → HPlace k Fb) (ta : Fin γ → k) (Bb : HDiv k Fb) (ψb : Fb)
      (fb : Fin (s + 1) → Fb), ResidueFieldLiftingData k Fb γ l gb Db m N s W' tb Zt W ta Bb ψb fb

def LiftingChoicesFromResidueData : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (hall : AllDegOne E F) (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (l : ℕ), l.Prime → (l : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F →
    ∀ (gb : Fb), gb ≠ 0 → IsDivOf (IsLocalRing.ResidueField O) Fb gb (G.redDiv2 h D) →
    ∀ γ : ℕ, IsGenus (IsLocalRing.ResidueField O) Fb γ →
    ∀ (m N s : ℕ) (W' : Fin m → HPlace (IsLocalRing.ResidueField O) Fb) (tb : Fb)
      (Zt : HDiv (IsLocalRing.ResidueField O) Fb) (W : Fin γ → HPlace (IsLocalRing.ResidueField O) Fb)
      (ta : Fin γ → IsLocalRing.ResidueField O) (Bb : HDiv (IsLocalRing.ResidueField O) Fb)
      (ψb : Fb) (fb : Fin (s + 1) → Fb),
      ResidueFieldLiftingData (IsLocalRing.ResidueField O) Fb γ l gb (G.redDiv2 h D) m N s W' tb Zt W ta Bb ψb fb →
    ∃ (t : F) (G0 : HDiv E F) (ph : Fin (s + 1) → F) (Q : Fin γ → HPlace E F),
      s + γ = l * γ ∧ t ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red t) ∧
      FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin E ({t} : Set F)) F ∧
      FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb ∧
      Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
        Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb ∧
      Function.Injective ta ∧
      (∀ i, IsUnif (W i) (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i))) ∧
      (∀ i (V : HPlace (IsLocalRing.ResidueField O) Fb),
        V.1.valuation (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i)) < 1 →
        G.redDiv2 h G0 V = 0) ∧
      (∀ V : HPlace E F, t ∉ V.1 → G.red t ∉ (G.redPt2 h V (hall V)).1) ∧
      (∀ V : HPlace E F, t ∈ V.1 → G0 V ≠ 0 → ∀ i,
        ¬ (G.redPt2 h V (hall V)).1.valuation
          (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (ta i)) < 1) ∧
      HDiv.deg G0 = l * γ ∧
      (∀ r, ph r ∈ G.A ∧ ph r ∈ LSp G0 ∧ IsIntegral (Algebra.adjoin E ({t} : Set F)) (ph r)) ∧
      (∀ r, G.red (ph r) ∈ LSp (G.redDiv2 h G0)) ∧
      LinearIndependent (IsLocalRing.ResidueField O) (fun r => G.red (ph r)) ∧
      IsDivOf (IsLocalRing.ResidueField O) Fb (G.red (ph 0))
        (l • ∑ i, Finsupp.single (W i) (1 : ℤ) - G.redDiv2 h G0) ∧
      Module.finrank (IsLocalRing.ResidueField O) (LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) = 1 ∧
      (∀ i, G.redPt2 h (Q i) (hall (Q i)) = W i) ∧
      l • ∑ i, Finsupp.single (Q i) (1 : ℤ) - D - G0 ∈ Prin E F

end G
end PadicSections
