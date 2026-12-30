import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def UnramifiedLTowerHasGoodReduction : Prop :=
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
          R'.redSet = PlacesOverSet R.redSet ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) ∧
        (∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
        FiniteDimensional Fb Fb' ∧ IsGalois Fb Fb' ∧
        Module.finrank Fb Fb' = Module.finrank F F' ∧ IsUnramifiedOffPlaces R.redSet Fb' ∧
        ∃ φ : (F' ≃ₐ[F] F') ≃* (Fb' ≃ₐ[Fb] Fb'),
          ∀ (σ : F' ≃ₐ[F] F') (a : F'), a ∈ R'.Gr.A → R'.Gr.red (σ a) = φ σ (R'.Gr.red a)

def UnramifiedLTowerLifts : Prop :=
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
          R'.redSet = PlacesOverSet R.redSet ∧
          ∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)


def ConstantCurveGaussReduction : Prop :=
  ∀ (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om] (O : ValuationSubring Om),
    IsAlgClosed Om → O ≠ ⊤ → (∀ c : k, algebraMap k Om c ∈ O) →
    (∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) →
    ∀ (L : Type) [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L],
      (∀ (c : k) (h : algebraMap k Om c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      IsFunField k L →
    ∀ (F : Type) [Field F] [Algebra Om F] [Algebra L F],
      (∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c)) →
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
        LinearIndependent Om (fun i => algebraMap L F (b i))) →
      IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤ →
      ∃ G : GoodRed Om O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
        G.NoDefect ∧
        (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → Om),
          (∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O) ∧
        (∀ (xi : L →ₐ[k] Om) (P : HPlace Om F),
          (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap Om F (xi a)) < 1) →
          ∀ W : HPlace (IsLocalRing.ResidueField O) L, W.1 = O.comap xi.toRingHom → G.RedAt P W) ∧
        (∀ (P : HPlace Om F) (Q : HPlace (IsLocalRing.ResidueField O) L),
          P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)

end G
end PadicSections
