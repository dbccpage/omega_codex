import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def PrimePowerDegreeGoodReduction (l a : ℕ) : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F'], Module.finrank F F' = l ^ a →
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
        (∀ x : F, x ∈ R.Gr.A → R'.Gr.red (algebraMap F F' x) = algebraMap Fb Fb' (R.Gr.red x)) ∧
        FiniteDimensional Fb Fb' ∧ Module.finrank Fb Fb' = l ^ a ∧ IsUnramifiedOffPlaces R.redSet Fb'

def DegreeOneGoodReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'],
      Module.finrank F F' = 1 →
      ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
        (_ : Algebra (IsLocalRing.ResidueField O) Fb')
        (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
        R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) ∧
        (∀ x : F, x ∈ R.Gr.A → R'.Gr.red (algebraMap F F' x) = algebraMap Fb Fb' (R.Gr.red x)) ∧
        FiniteDimensional Fb Fb' ∧ Module.finrank Fb Fb' = 1 ∧ IsUnramifiedOffPlaces R.redSet Fb'

end G
end PadicSections
