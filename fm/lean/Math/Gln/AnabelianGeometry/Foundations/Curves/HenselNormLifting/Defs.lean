import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ClassesFromPoints

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def AffineFunctionFamily {K L : Type} [Field K] [Field L] [Algebra K L] {s : ℕ} (ph : Fin (s + 1) → L)
    (c : Fin s → K) : L :=
  ph 0 + ∑ r : Fin s, algebraMap K L (c r) * ph r.succ

def HasseDerivativeEquation {R : Type} [CommRing R] {s g : ℕ} (Th : Polynomial (MvPolynomial (Fin s) R))
    (i : Fin g) (j : ℕ) : MvPolynomial (Fin s ⊕ Fin g) R :=
  Polynomial.eval₂ (MvPolynomial.rename Sum.inl).toRingHom (MvPolynomial.X (Sum.inr i))
    (Polynomial.hasseDeriv j Th)

def NormPolynomialReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (G : GoodRed E O F Fb) (t : F), t ∈ G.A →
    Transcendental (IsLocalRing.ResidueField O) (G.red t) →
    FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F →
    FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb →
    Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
      Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb →
    ∀ (s : ℕ) (ph : Fin (s + 1) → F), (∀ r, ph r ∈ G.A) →
      (∀ r, IsIntegral (Algebra.adjoin E ({t} : Set F)) (ph r)) →
    ∃ Th : Polynomial (MvPolynomial (Fin s) O),
      (∀ c : Fin s → O, Polynomial.eval₂ ((algebraMap E F).comp O.subtype) t
          (Th.map (MvPolynomial.eval c)) =
        ((Algebra.norm (IntermediateField.adjoin E ({t} : Set F))
          (AffineFunctionFamily ph (fun r => (c r : E))) : _) : F)) ∧
      ∀ cb : Fin s → IsLocalRing.ResidueField O,
        Polynomial.eval₂ (algebraMap (IsLocalRing.ResidueField O) Fb) (G.red t)
          ((Th.map (MvPolynomial.map (IsLocalRing.residue O))).map (MvPolynomial.eval cb)) =
        ((Algebra.norm (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb))
          (AffineFunctionFamily (fun r => G.red (ph r)) cb) : _) : Fb)

def HasseJacobianNonvanishing : Prop :=
  ∀ (k Fb : Type) [Field k] [IsAlgClosed k] [Field Fb] [Algebra k Fb], IsFunField k Fb →
    ∀ tb : Fb, Transcendental k tb →
    FiniteDimensional (IntermediateField.adjoin k ({tb} : Set Fb)) Fb →
    Algebra.IsSeparable (IntermediateField.adjoin k ({tb} : Set Fb)) Fb →
    ∀ (n g s : ℕ), (n : k) ≠ 0 →
    ∀ (W : Fin g → HPlace k Fb) (ta : Fin g → k) (Gb : HDiv k Fb) (fb : Fin (s + 1) → Fb),
      Function.Injective ta → (∀ i, IsUnif (W i) (tb - algebraMap k Fb (ta i))) →
      (∀ i (V : HPlace k Fb), V.1.valuation (tb - algebraMap k Fb (ta i)) < 1 → Gb V = 0) →
      (∀ r, fb r ∈ LSp Gb) → LinearIndependent k fb →
      IsDivOf k Fb (fb 0) (n • ∑ i, Finsupp.single (W i) (1 : ℤ) - Gb) →
      Module.finrank k (LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) = 1 →
    ∀ Th : Polynomial (MvPolynomial (Fin s) k),
      (∀ cb : Fin s → k, Polynomial.eval₂ (algebraMap k Fb) tb (Th.map (MvPolynomial.eval cb)) =
        ((Algebra.norm (IntermediateField.adjoin k ({tb} : Set Fb)) (AffineFunctionFamily fb cb) : _) : Fb)) →
    (∀ i, ∀ j < n, MvPolynomial.eval (Sum.elim 0 ta) (HasseDerivativeEquation Th i j) = 0) ∧
    ∀ v : Fin s ⊕ Fin g → k,
      (∀ i, ∀ j < n, ∑ x, v x * MvPolynomial.eval (Sum.elim 0 ta)
          (MvPolynomial.pderiv x (HasseDerivativeEquation Th i j)) = 0) → v = 0

def NormLiftZeroCount : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (hall : AllDegOne E F) (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (t : F), t ∈ G.A →
    FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F →
    Algebra.IsSeparable (IntermediateField.adjoin E ({t} : Set F)) F →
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

def NormLiftingChoices : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsClosedEquicharRankOneValuedField E O → ∀ (hall : AllDegOne E F) (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (l : ℕ), l.Prime → (l : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ D : HDiv E F, D ∈ DegreeZeroDivisors E F → G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb →
    ∃ (t : F) (g s : ℕ) (W : Fin g → HPlace (IsLocalRing.ResidueField O) Fb)
      (ta : Fin g → IsLocalRing.ResidueField O) (G0 : HDiv E F) (ph : Fin (s + 1) → F)
      (Q : Fin g → HPlace E F),
      s + g = l * g ∧ t ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red t) ∧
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
      HDiv.deg G0 = l * g ∧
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
