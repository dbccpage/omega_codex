import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerStepConclusion

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V IntermediateField

def ReductionDatumTransport : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (Fb' : Type) [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb'] (S : Set (HPlace E F)),
    IsClosedEquicharRankOneValuedField E O → ∀ (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb') (R : GoodReductionWithPlaces E O F Fb S),
      ∃ R' : GoodReductionWithPlaces E O F Fb' S, R'.Gr.A = R.Gr.A ∧ ∀ a ∈ R.Gr.A, R'.Gr.red a = e (R.Gr.red a)

theorem valuationSubring_comap_id {F : Type} [Field F] (A : ValuationSubring F) :
    A.comap (RingHom.id F) = A := by
  ext; rfl

theorem placesOverSet_self {K F : Type} [Field K] [Field F] [Algebra K F] (S : Set (HPlace K F)) :
    PlacesOverSet (F := F) (F' := F) S = S := by
  ext P
  simp only [PlacesOverSet, Set.mem_ofPred_eq, Algebra.algebraMap_self, valuationSubring_comap_id]
  constructor
  · rintro ⟨Q, hQ, h⟩
    have : P = Q := Subtype.ext h
    exact this ▸ hQ
  · intro h; exact ⟨P, h, rfl⟩

set_option linter.unusedVariables false in
theorem towerLiftConclusion_of_finrank_eq_one (hT : ReductionDatumTransport) (E : Type) [Field E] (O : ValuationSubring E)
    (F : Type) [Field F] [Algebra E F] (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F)) (hE : IsClosedEquicharRankOneValuedField E O)
    (R : GoodReductionWithPlaces E O F Fb S) (Fb' : Type) [Field Fb'] [Algebra Fb Fb']
    [Algebra (IsLocalRing.ResidueField O) Fb'] [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb']
    [FiniteDimensional Fb Fb'] (h1 : Module.finrank Fb Fb' = 1) :
    TowerLiftConclusion E O F Fb S R Fb' := by
  have hsurj : Function.Surjective (algebraMap Fb Fb') := by
    intro x
    have hb : (⊥ : IntermediateField Fb Fb') = ⊤ := bot_eq_top_iff_finrank_eq_one.2 h1
    have : x ∈ (⊥ : IntermediateField Fb Fb') := hb ▸ IntermediateField.mem_top
    exact IntermediateField.mem_bot.1 this
  let e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb' :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom _ Fb Fb') ⟨(algebraMap Fb Fb').injective, hsurj⟩
  have he : ∀ x, e x = algebraMap Fb Fb' x := fun _ => rfl
  obtain ⟨R0, hA, hr⟩ := hT E O F Fb Fb' S hE e R
  let R' : GoodReductionWithPlaces E O F Fb' (PlacesOverSet (F := F) (F' := F) S) :=
    ReductionDatumOfSetEq R0 (placesOverSet_self S).symm
  have hmem : ∀ x, x ∈ R'.Gr.A ↔ x ∈ R.Gr.A := fun x => by
    change x ∈ R0.Gr.A ↔ _; rw [hA]
  have hred : ∀ a ∈ R.Gr.A, R'.Gr.red a = algebraMap Fb Fb' (R.Gr.red a) := fun a ha => by
    rw [← he]; exact hr a ha
  have hat : ∀ P W', R'.Gr.RedAt P W' → R.Gr.RedAt P (PlaceBelowAlgebraic (F := Fb) W') := by
    rintro P W' ⟨f, hf, hreg, hW⟩
    refine ⟨f, (hmem f).1 hf, hreg, fun h => hW ?_⟩
    rw [hred f ((hmem f).1 hf)]
    exact h
  have hat' : ∀ P W', R.Gr.RedAt P (PlaceBelowAlgebraic (F := Fb) W') → R'.Gr.RedAt P W' := by
    rintro P W' ⟨f, hf, hreg, hW⟩
    refine ⟨f, (hmem f).2 hf, hreg, fun h => hW ?_⟩
    rw [hred f hf] at h
    exact h
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, by rw [Module.finrank_self, h1], ?_, R', ?_, ?_, ?_, ?_⟩
  · intro W V hV hWV t ht
    have : W = V := Subtype.ext (by rw [hWV, Algebra.algebraMap_self, valuationSubring_comap_id])
    rw [this, Algebra.algebraMap_self]; exact ht
  · rw [Algebra.algebraMap_self, valuationSubring_comap_id]
    ext x; exact hmem x
  · intro P' W' P W hP hW hRW
    have hPP : P = P' := Subtype.ext (by rw [hP, Algebra.algebraMap_self, valuationSubring_comap_id])
    have hWW : W = PlaceBelowAlgebraic (F := Fb) W' := Subtype.ext hW
    rw [hPP, hWW]
    exact hat P' W' hRW
  · ext W'
    constructor
    · rintro ⟨P, hP, hRW⟩
      refine ⟨PlaceBelowAlgebraic (F := Fb) W', ⟨P, (placesOverSet_self S) ▸ hP, hat P W' hRW⟩, rfl⟩
    · rintro ⟨W, ⟨P, hP, hRW⟩, hWW⟩
      have : W = PlaceBelowAlgebraic (F := Fb) W' := Subtype.ext hWW.symm
      refine ⟨P, (placesOverSet_self S).symm ▸ hP, hat' P W' (this ▸ hRW)⟩
  · intro a ha
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact hred a ha

end G
end PadicSections
