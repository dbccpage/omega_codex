import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F F' : Type} [Field F] [Field F']
  [Algebra E F] [Algebra E F'] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodReductionMapAlgEquiv_redAt_iff (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (V : HPlace E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    (GoodReductionMapAlgEquiv G e).RedAt (PlaceMapAlgEquiv e V) W ↔ G.RedAt V W := by
  constructor
  · rintro ⟨f', hA, hV, hW⟩
    obtain ⟨f, rfl⟩ := e.surjective f'
    refine ⟨f, (apply_mem_goodReductionMapAlgEquiv_iff G e f).1 hA, fun U hU => ?_, ?_⟩
    · have := hV (PlaceMapAlgEquiv e U) (fun h => hU ((PlaceCongr e).injective h))
      exact (placeMapAlgEquiv_mem' e U f).1 this
    · rwa [goodReductionMapAlgEquiv_red] at hW
  · rintro ⟨f, hA, hV, hW⟩
    refine ⟨e f, (apply_mem_goodReductionMapAlgEquiv_iff G e f).2 hA, fun U' hU => ?_, ?_⟩
    · obtain ⟨U, rfl⟩ := (PlaceCongr e).surjective U'
      refine (placeMapAlgEquiv_mem' e U f).2 (hV U fun h => hU ?_)
      rw [h]; rfl
    · rwa [goodReductionMapAlgEquiv_red]

theorem degreeOnePlaceReductionUnique_mapAlgEquiv (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (h : G.DegreeOnePlaceReductionUnique) :
    (GoodReductionMapAlgEquiv G e).DegreeOnePlaceReductionUnique := by
  intro V' hV'
  obtain ⟨V, rfl⟩ := (PlaceCongr e).surjective V'
  change (PlaceMapAlgEquiv e V).deg = 1 at hV'
  rw [placeMapAlgEquiv_deg] at hV'
  obtain ⟨⟨W, hW, hd⟩, hu⟩ := h V hV'
  refine ⟨⟨W, (goodReductionMapAlgEquiv_redAt_iff G e V W).2 hW, hd⟩, fun W₁ W₂ h₁ h₂ => ?_⟩
  exact hu W₁ W₂ ((goodReductionMapAlgEquiv_redAt_iff G e V W₁).1 h₁) ((goodReductionMapAlgEquiv_redAt_iff G e V W₂).1 h₂)

theorem goodReductionMapAlgEquiv_redPt2 (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (h : G.DegreeOnePlaceReductionUnique)
    (h' : (GoodReductionMapAlgEquiv G e).DegreeOnePlaceReductionUnique) (V : HPlace E F) (hV : V.deg = 1)
    (hV' : (PlaceMapAlgEquiv e V).deg = 1) :
    (GoodReductionMapAlgEquiv G e).redPt2 h' (PlaceMapAlgEquiv e V) hV' = G.redPt2 h V hV := by
  unfold GoodRed.redPt2
  apply (h V hV).2
  · exact (goodReductionMapAlgEquiv_redAt_iff G e V _).1 (h' _ hV').1.choose_spec.1
  · exact (h V hV).1.choose_spec.1

theorem goodReductionMapAlgEquiv_redDiv2 (G : GoodRed E O F Fb) (e : F ≃ₐ[E] F') (h : G.DegreeOnePlaceReductionUnique)
    (h' : (GoodReductionMapAlgEquiv G e).DegreeOnePlaceReductionUnique) (D : HDiv E F) :
    (GoodReductionMapAlgEquiv G e).redDiv2 h' (DivisorCongr e D) = G.redDiv2 h D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' hD hD' => rw [map_add, map_add, map_add, hD, hD']
  | single V n =>
    rw [divisorCongr_single]
    unfold GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    by_cases hV : V.deg = 1
    · have hV' : (PlaceMapAlgEquiv e V).deg = 1 := by rw [placeMapAlgEquiv_deg]; exact hV
      rw [dif_pos hV, dif_pos hV', goodReductionMapAlgEquiv_redPt2 G e h h' V hV hV']
    · have hV' : ¬ (PlaceMapAlgEquiv e V).deg = 1 := by rw [placeMapAlgEquiv_deg]; exact hV
      rw [dif_neg hV, dif_neg hV']

end G
end PadicSections
