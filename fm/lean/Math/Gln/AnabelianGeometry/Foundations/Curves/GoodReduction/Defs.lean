import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def IsClosedEquicharRankOneValuedField (E : Type) [Field E] (O : ValuationSubring E) : Prop :=
  IsAlgClosed E ∧ O ≠ ⊤ ∧ IsAlgClosed (IsLocalRing.ResidueField O) ∧
    (∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}) ∧
    ringChar E = ringChar (IsLocalRing.ResidueField O)

structure GoodReductionWithPlaces (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) where
  Gr : GoodRed E O F Fb
  nd : Gr.NoDefect
  h : Gr.DegreeOnePlaceReductionUnique
  hd : ∀ D ∈ DegreeZeroDivisors E F, Gr.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb
  hp : ∀ D ∈ Prin E F, Gr.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb
  fin : S.Finite
  inj : ∀ P ∈ S, ∀ Q ∈ S, ∀ W : HPlace (IsLocalRing.ResidueField O) Fb,
    Gr.RedAt P W → Gr.RedAt Q W → P = Q

def IsDivisorDivisibleOff {K F : Type} [Field K] [Field F] [Algebra K F] (S : Set (HPlace K F)) (n : ℕ) (f : F) :
    Prop :=
  f ≠ 0 ∧ ∃ D : HDiv K F, IsDivOf K F f D ∧ ∀ P, P ∉ S → (n : ℤ) ∣ D P

def MultivariateHenselLemma : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E), IsClosedEquicharRankOneValuedField E O →
    ∀ (n : ℕ) (P : Fin n → MvPolynomial (Fin n) O) (a : Fin n → O),
      (∀ i, IsLocalRing.residue O (MvPolynomial.eval a (P i)) = 0) →
      IsUnit (IsLocalRing.residue O (Matrix.det
        (Matrix.of fun i j => MvPolynomial.eval a (MvPolynomial.pderiv j (P i))))) →
      ∃ b : Fin n → O, (∀ i, MvPolynomial.eval b (P i) = 0) ∧
        ∀ i, IsLocalRing.residue O (b i) = IsLocalRing.residue O (a i)

def ReductionOfNonPowerIsNonPower : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S) (f : F) (hf : f ∈ R.Gr.A), IsDivisorDivisibleOff S l f → R.Gr.red f ≠ 0 →
      (¬ ∃ c : F, c ^ l = f) → ¬ ∃ c : Fb, c ^ l = R.Gr.res ⟨f, hf⟩

def PlacesOverSet {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] (S : Set (HPlace K F)) : Set (HPlace K F') :=
  {P' | ∃ P ∈ S, P'.1.comap (algebraMap F F') = P.1}

def KummerStepGoodReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S) (f : F) (hf : f ∈ R.Gr.A), IsDivisorDivisibleOff S l f →
      (¬ ∃ c : Fb, c ^ l = R.Gr.res ⟨f, hf⟩) →
    ∀ (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (y : F'),
      y ^ l = algebraMap F F' f → IntermediateField.adjoin F ({y} : Set F') = ⊤ →
    ∀ (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'] (yb : Fb'),
      yb ^ l = algebraMap Fb Fb' (R.Gr.res ⟨f, hf⟩) →
      IntermediateField.adjoin Fb ({yb} : Set Fb') = ⊤ →
      ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
        R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) ∧
        (∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
        R'.Gr.red y = yb

def DivisibleDivisorFunctionLifting : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S) (gb : Fb) (Db : HDiv (IsLocalRing.ResidueField O) Fb), gb ≠ 0 →
      IsDivOf _ Fb gb Db → (∀ W, (¬ ∃ P ∈ S, R.Gr.RedAt P W) → (l : ℤ) ∣ Db W) →
      ∃ (f : F) (hf : f ∈ R.Gr.A) (cb : Fb), IsDivisorDivisibleOff S l f ∧ cb ≠ 0 ∧
        R.Gr.res ⟨f, hf⟩ = gb * cb ^ l


def IsUnramifiedOffPlaces {K F : Type} [Field K] [Field F] [Algebra K F] (S : Set (HPlace K F))
    (F' : Type) [Field F'] [Algebra K F'] [Algebra F F'] : Prop :=
  ∀ (W : HPlace K F') (V : HPlace K F), V ∉ S → V.1 = W.1.comap (algebraMap F F') →
    ∀ t : F, IsUnif V t → IsUnif W (algebraMap F F' t)

def GoodReductionWithPlaces.redSet {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] {S : Set (HPlace E F)}
    (R : GoodReductionWithPlaces E O F Fb S) : Set (HPlace (IsLocalRing.ResidueField O) Fb) :=
  {W | ∃ P ∈ S, R.Gr.RedAt P W}

def UnramifiedLExtensionGoodReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F'], (∃ a : ℕ, Module.finrank F F' = l ^ a) →
      IsUnramifiedOffPlaces S F' →
      ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
        (_ : Algebra (IsLocalRing.ResidueField O) Fb')
        (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
        R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) ∧
        (∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
        FiniteDimensional Fb Fb' ∧ IsGalois Fb Fb' ∧
        Module.finrank Fb Fb' = Module.finrank F F' ∧ IsUnramifiedOffPlaces R.redSet Fb' ∧
        ∃ φ : (F' ≃ₐ[F] F') ≃* (Fb' ≃ₐ[Fb] Fb'),
          ∀ (σ : F' ≃ₐ[F] F') (a : F'), a ∈ R'.Gr.A → R'.Gr.red (σ a) = φ σ (R'.Gr.red a)

def UnramifiedLExtensionLiftsFromReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb']
      [FiniteDimensional Fb Fb'] [IsGalois Fb Fb'], (∃ a : ℕ, Module.finrank Fb Fb' = l ^ a) →
      IsUnramifiedOffPlaces R.redSet Fb' →
      ∃ (F' : Type) (_ : Field F') (_ : Algebra F F') (_ : Algebra E F')
        (_ : IsScalarTower E F F'),
        FiniteDimensional F F' ∧ IsGalois F F' ∧ Module.finrank F F' = Module.finrank Fb Fb' ∧
        IsUnramifiedOffPlaces S F' ∧
        ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
          R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
          ∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)

end G
end PadicSections
