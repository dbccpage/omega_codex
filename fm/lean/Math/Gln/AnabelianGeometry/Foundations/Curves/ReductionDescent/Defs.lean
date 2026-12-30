import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GaloisTransitiveOnValuationSubrings : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (B₁ B₂ : ValuationSubring L), B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L) →
    ∃ σ : L ≃ₐ[K] L, B₂ = B₁.comap (σ.symm : L →+* L)

def PrimePowerExtensionHasKummerSubfield : Prop :=
  ∀ (E F F' : Type) [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F'] [Algebra E F']
    [IsScalarTower E F F'] [FiniteDimensional F F'] [IsGalois F F'] (l a : ℕ), IsAlgClosed E →
    l.Prime → (l : E) ≠ 0 → Module.finrank F F' = l ^ (a + 1) →
    ∃ K : IntermediateField F F', IsGalois F K ∧ Module.finrank F K = l ∧
      ∃ (y : K) (f : F), y ^ l = algebraMap F K f ∧ IntermediateField.adjoin F ({y} : Set K) = ⊤

def KummerCoverUnramifiedOff : Prop :=
  ∀ (k Fb Fb' : Type) [Field k] [Field Fb] [Field Fb'] [Algebra k Fb] [Algebra Fb Fb']
    [Algebra k Fb'] [IsScalarTower k Fb Fb'], IsAlgClosed k → IsFunField k Fb → IsFunField k Fb' →
    ∀ (T : Set (HPlace k Fb)) (l : ℕ), 0 < l → (l : k) ≠ 0 → ∀ (g : Fb) (yb : Fb'),
      yb ^ l = algebraMap Fb Fb' g → IntermediateField.adjoin Fb ({yb} : Set Fb') = ⊤ →
      IsDivisorDivisibleOff T l g → IsUnramifiedOffPlaces T Fb'

def TowerReductionInductionStep : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F'], IsUnramifiedOffPlaces S F' →
    ∀ (K : IntermediateField F F'), IsGalois F K → Module.finrank F K = l →
    ∀ (y : K) (f : F), y ^ l = algebraMap F K f → IntermediateField.adjoin F ({y} : Set K) = ⊤ →
      ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
        (_ : Algebra (IsLocalRing.ResidueField O) Fb')
        (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      ∃ R' : GoodReductionWithPlaces E O K Fb' (PlacesOverSet S),
        R'.Gr.A.comap (algebraMap F K) = R.Gr.A ∧
        (∀ (P' : HPlace E K) (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F K) →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
        (∀ B : ValuationSubring K, B.comap (algebraMap F K) = R.Gr.A → B = R'.Gr.A) ∧
        (∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F K a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
        FiniteDimensional Fb Fb' ∧ Module.finrank Fb Fb' = l ∧ IsUnramifiedOffPlaces R.redSet Fb'

def GaloisGroupOfReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (l a : ℕ),
    IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (G : GoodRed E O F Fb)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F']
      (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'] [FiniteDimensional Fb Fb']
      (G' : GoodRed E O F' Fb'), Module.finrank F F' = l ^ a →
      G'.A.comap (algebraMap F F') = G.A →
      (∀ B : ValuationSubring F', B.comap (algebraMap F F') = G.A → B = G'.A) →
      (∀ x : F, x ∈ G.A → G'.red (algebraMap F F' x) = algebraMap Fb Fb' (G.red x)) →
      Module.finrank Fb Fb' = Module.finrank F F' →
      IsGalois Fb Fb' ∧ ∃ φ : (F' ≃ₐ[F] F') ≃* (Fb' ≃ₐ[Fb] Fb'),
        ∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ G'.A → G'.red (σ x) = φ σ (G'.red x)

def ReductionOfPlacesOver : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F']
      (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'] [FiniteDimensional Fb Fb']
      [IsGalois Fb Fb'] (R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S)),
      R'.Gr.A.comap (algebraMap F F') = R.Gr.A →
      (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) →
      (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
        (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
        W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) →
      (∀ (x : F), x ∈ R.Gr.A → R'.Gr.red (algebraMap F F' x) = algebraMap Fb Fb' (R.Gr.red x)) →
      ∀ φ : (F' ≃ₐ[F] F') ≃* (Fb' ≃ₐ[Fb] Fb'),
        (∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ R'.Gr.A → R'.Gr.red (σ x) = φ σ (R'.Gr.red x)) →
        R'.redSet = PlacesOverSet R.redSet

end G
end PadicSections
