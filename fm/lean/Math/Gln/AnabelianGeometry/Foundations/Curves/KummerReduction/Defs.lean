import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def KummerExtensionDegree : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (l : ℕ) (a : K) (y : L), l.Prime →
    (¬ ∃ c : K, c ^ l = a) → y ^ l = algebraMap K L a →
    IntermediateField.adjoin K ({y} : Set L) = ⊤ →
    FiniteDimensional K L ∧ Module.finrank K L = l

def KummerGaussRingUnique : Prop :=
  ∀ (F : Type) [Field F] (A : ValuationSubring F) (Fb : Type) [Field Fb] (res : A →+* Fb),
    Function.Surjective res → (∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) →
    ∀ (l : ℕ), l.Prime → ∀ (f : F) (hf : f ∈ A), (¬ ∃ c : Fb, c ^ l = res ⟨f, hf⟩) →
    ∀ (F' : Type) [Field F'] [Algebra F F'] (y : F'),
      y ^ l = algebraMap F F' f → IntermediateField.adjoin F ({y} : Set F') = ⊤ →
    ∀ (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] (yb : Fb'),
      yb ^ l = algebraMap Fb Fb' (res ⟨f, hf⟩) → IntermediateField.adjoin Fb ({yb} : Set Fb') = ⊤ →
      ∃ (A' : ValuationSubring F') (res' : A' →+* Fb'),
        A'.comap (algebraMap F F') = A ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = A → B = A') ∧
        (∀ z : F', ∃ a : F, A'.valuation z = A'.valuation (algebraMap F F' a)) ∧
        Function.Surjective res' ∧ (∀ a : A', res' a = 0 ↔ A'.valuation (a : F') < 1) ∧
        (∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ A'),
          res' ⟨algebraMap F F' a, ha'⟩ = algebraMap Fb Fb' (res ⟨a, ha⟩)) ∧
        ∃ hy : y ∈ A', res' ⟨y, hy⟩ = yb

def KummerCoverHurwitz : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] (l : ℕ) (y : F') (f : F) (D : HDiv k F), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → y ^ l = algebraMap F F' f → IsDivOf k F f D →
    IntermediateField.adjoin F ({y} : Set F') = ⊤ → Module.finrank F F' = l →
    IsFunField k F → IsFunField k F' →
    ∀ (g : ℤ) (s : Finset (HPlace k F)), IsGenus k F g → (∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) →
      ∃ g' : ℤ, IsGenus k F' g' ∧ 2 * g' = l * (2 * g - 2) + 2 + (l - 1) * (s.card : ℤ)

def FinitePlacesOverPlace : Prop :=
  ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'], FiniteDimensional F F' → ∀ P : HPlace k F,
      {P' : HPlace k F' | P'.1.comap (algebraMap F F') = P.1}.Finite

def KummerReductionRestricts : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (l : ℕ)
    (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
    [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'],
    IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (G : GoodRed E O F Fb), G.NoDefect → ∀ (f : F) (y : F'), f ∈ G.A → G.A.valuation f = 1 →
      y ^ l = algebraMap F F' f → IntermediateField.adjoin F ({y} : Set F') = ⊤ →
      Module.finrank F F' = l →
    ∀ (G' : GoodRed E O F' Fb'), G'.NoDefect → y ∈ G'.A →
      IntermediateField.adjoin Fb ({G'.red y} : Set Fb') = ⊤ → Module.finrank Fb Fb' = l →
      G'.A.comap (algebraMap F F') = G.A →
      (∀ a : F, a ∈ G.A → G'.red (algebraMap F F' a) = algebraMap Fb Fb' (G.red a)) →
      ∀ (V : HPlace E F) (V' : HPlace E F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O) Fb'),
        V'.1.comap (algebraMap F F') = V.1 → G.RedAt V W → G'.RedAt V' W' →
        W'.1.comap (algebraMap Fb Fb') = W.1

def KummerReductionSeparatesPlaces : Prop :=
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
    ∀ (G' : GoodRed E O F' Fb'), G'.NoDefect → G'.DegreeOnePlaceReductionUnique →
      G'.A.comap (algebraMap F F') = R.Gr.A →
      (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = G'.A) →
      (∀ a : F, a ∈ R.Gr.A → G'.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) →
      G'.red y = yb →
      ∀ P ∈ S, ∀ (P₁ P₂ : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb'),
        P₁.1.comap (algebraMap F F') = P.1 → P₂.1.comap (algebraMap F F') = P.1 →
        G'.RedAt P₁ W' → G'.RedAt P₂ W' → P₁ = P₂

end G
end PadicSections
