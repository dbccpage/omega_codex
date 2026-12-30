import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ReducedPlaces

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

def ReductionDatumOfSetEq {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S1 S2 : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S1) (h : S1 = S2) : GoodReductionWithPlaces E O F Fb S2 where
  Gr := R.Gr
  nd := R.nd
  h := R.h
  hd := R.hd
  hp := R.hp
  fin := h ▸ R.fin
  inj := fun P hP Q hQ W h1 h2 => R.inj P (h ▸ hP) Q (h ▸ hQ) W h1 h2

set_option linter.unusedVariables false in
theorem towerLiftConclusion_of_kummer_reduction (hD : UnramifiedLTowerHasGoodReduction) (E : Type) [Field E] (O : ValuationSubring E)
    (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (l : ℕ) (hE : IsClosedEquicharRankOneValuedField E O)
    (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O F Fb S)
    (K : Type) [Field K] [Algebra Fb K] [Algebra (IsLocalRing.ResidueField O) K]
    (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra K Fb'] [IsScalarTower Fb K Fb']
    [Algebra (IsLocalRing.ResidueField O) Fb'] [IsScalarTower (IsLocalRing.ResidueField O) K Fb']
    [FiniteDimensional K Fb']
    (F'' : Type) [Field F''] [Algebra F F''] [Algebra E F''] [IsScalarTower E F F'']
    (R'' : GoodReductionWithPlaces E O F'' K (PlacesOverSet S)) (hunr'' : IsUnramifiedOffPlaces S F'')
    (hc'' : R''.Gr.A.comap (algebraMap F F'') = R.Gr.A)
    (hrat'' : ∀ (P' : HPlace E F'') (W' : HPlace (IsLocalRing.ResidueField O) K) (P : HPlace E F)
      (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F'') →
      W.1 = W'.1.comap (algebraMap Fb K) → R''.Gr.RedAt P' W' → R.Gr.RedAt P W)
    (hred'' : ∀ a : F, a ∈ R.Gr.A → R''.Gr.red (algebraMap F F'' a) = algebraMap Fb K (R.Gr.red a))
    (F' : Type) [Field F'] [Algebra F'' F'] [Algebra F F'] [Algebra E F'] [IsScalarTower F F'' F']
    [IsScalarTower E F'' F'] [IsScalarTower E F F'] [FiniteDimensional F'' F']
    [FiniteDimensional F F'] [IsGalois F F'] (hdeg' : ∃ a : ℕ, Module.finrank F F' = l ^ a)
    (hrank : Module.finrank F F' = Module.finrank Fb Fb')
    (hunr' : IsUnramifiedOffPlaces (PlacesOverSet (F := F) (F' := F'') S) F')
    (R0 : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet (F := F'') (F' := F') (PlacesOverSet (F := F) (F' := F'') S)))
    (hc0 : R0.Gr.A.comap (algebraMap F'' F') = R''.Gr.A)
    (hrat0 : ∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F'')
      (W : HPlace (IsLocalRing.ResidueField O) K), P.1 = P'.1.comap (algebraMap F'' F') →
      W.1 = W'.1.comap (algebraMap K Fb') → R0.Gr.RedAt P' W' → R''.Gr.RedAt P W)
    (hred0 : ∀ a : F'', a ∈ R''.Gr.A → R0.Gr.red (algebraMap F'' F' a) = algebraMap K Fb' (R''.Gr.red a)) :
    TowerLiftConclusion E O F Fb S R Fb' := by
  have hunrF : IsUnramifiedOffPlaces S F' := unr_trans S hunr'' hunr'
  let R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S) := ReductionDatumOfSetEq R0 (placesOverSet_placesOverSet S)
  have hc : R'.Gr.A.comap (algebraMap F F') = R.Gr.A := by
    change R0.Gr.A.comap (algebraMap F F') = R.Gr.A
    rw [IsScalarTower.algebraMap_eq F F'' F', ← ValuationSubring.comap_comap, hc0, hc'']
  have hred : ∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a) := by
    intro a ha
    have ha'' : algebraMap F F'' a ∈ R''.Gr.A := by rw [← hc''] at ha; exact ha
    change R0.Gr.red (algebraMap F F' a) = _
    rw [IsScalarTower.algebraMap_apply F F'' F', hred0 _ ha'', hred'' a ha,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨F', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hrank, hunrF, R', hc, ?_, ?_, hred⟩
  · intro P' W' P W hP hW hRW
    let P'' : HPlace E F'' := PlaceBelowAlgebraic (F := F'') P'
    let W'' : HPlace (IsLocalRing.ResidueField O) K := PlaceBelowAlgebraic (F := K) W'
    have h1 := hrat0 P' W' P'' W'' rfl rfl hRW
    refine hrat'' P'' W'' P W ?_ ?_ h1
    · rw [hP, IsScalarTower.algebraMap_eq F F'' F', ← ValuationSubring.comap_comap]; rfl
    · rw [hW, IsScalarTower.algebraMap_eq Fb K Fb', ← ValuationSubring.comap_comap]; rfl
  · exact redSet_eq_placesOverSet_redSet hD E O F Fb S l hE hl hl0 R F' hdeg' hunrF Fb' R' hc hred

end G
end PadicSections
