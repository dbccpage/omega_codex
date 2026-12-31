import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlacePullback

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

def TowerLiftConclusion (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (R : GoodReductionWithPlaces E O F Fb S) (Fb' : Type) [Field Fb'] [Algebra Fb Fb']
    [Algebra (IsLocalRing.ResidueField O) Fb'] : Prop :=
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

theorem redSet_eq_placesOverSet_redSet (hD : UnramifiedLTowerHasGoodReduction) (E : Type) [Field E] (O : ValuationSubring E)
    (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (l : ℕ) (hE : IsClosedEquicharRankOneValuedField E O)
    (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O F Fb S)
    (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    [FiniteDimensional F F'] [IsGalois F F'] (hdeg : ∃ a : ℕ, Module.finrank F F' = l ^ a)
    (hunr : IsUnramifiedOffPlaces S F') (Fb' : Type) [Field Fb'] [Algebra Fb Fb']
    [Algebra (IsLocalRing.ResidueField O) Fb'] (R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S))
    (hc : R'.Gr.A.comap (algebraMap F F') = R.Gr.A)
    (hred : ∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) :
    R'.redSet = PlacesOverSet R.redSet := by
  obtain ⟨Fb1, _, _, _, _, R1, hc1, -, hrs1, huniq1, hred1, -⟩ :=
    hD E O F Fb S l hE hl hl0 R F' hdeg hunr
  have hA : R1.Gr.A = R'.Gr.A := (huniq1 _ hc).symm
  obtain ⟨θ, hθ⟩ := exists_algEquiv_red_eq_of_ring_eq R1.Gr R'.Gr hA
  have halg := residue_algEquiv_algebraMap_of_red_compat R.Gr R1.Gr R'.Gr θ hθ hc1 hred1 hred
  exact redSet_eq_placesOverSet_of_algEquiv R R1 R' hA θ hθ halg hrs1

end G
end PadicSections
