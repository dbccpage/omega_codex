import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ResidueIsomorphism

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']

theorem parts_lemma5 (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (V : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    (GoodReductionCompEquiv G e).RedAt V (PlaceMapAlgEquiv e W) ↔ G.RedAt V W := by
  unfold GoodRed.RedAt
  simp only [goodReductionCompEquiv_ring, goodReductionCompEquiv_red, placeMapAlgEquiv_mem']

theorem parts_lemma4 (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (V : HPlace E F) (W' : HPlace (IsLocalRing.ResidueField O) Fb') :
    (GoodReductionCompEquiv G e).RedAt V W' ↔ G.RedAt V (PlaceMapAlgEquiv e.symm W') := by
  rw [← parts_lemma5 G e, placeMapAlgEquiv_apply_symm_apply]

theorem parts_lemma8 (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (h : G.DegreeOnePlaceReductionUnique) : (GoodReductionCompEquiv G e).DegreeOnePlaceReductionUnique := by
  intro V hV
  obtain ⟨⟨W, hW, hd⟩, hu⟩ := h V hV
  refine ⟨⟨PlaceMapAlgEquiv e W, (parts_lemma5 G e V W).2 hW, ?_⟩, ?_⟩
  · rw [placeMapAlgEquiv_deg]; exact hd
  · intro W1 W2 h1 h2
    rw [parts_lemma4] at h1 h2
    have := congrArg (PlaceMapAlgEquiv e) (hu _ _ h1 h2)
    rwa [placeMapAlgEquiv_apply_symm_apply, placeMapAlgEquiv_apply_symm_apply] at this

theorem parts_lemma7 (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F) (hV : V.deg = 1) :
    (GoodReductionCompEquiv G e).redPt2 (parts_lemma8 G e h) V hV =
      PlaceMapAlgEquiv e (G.redPt2 h V hV) := by
  have h1 : (GoodReductionCompEquiv G e).RedAt V
      ((GoodReductionCompEquiv G e).redPt2 (parts_lemma8 G e h) V hV) :=
    ((parts_lemma8 G e h) V hV).1.choose_spec.1
  have h2 : G.RedAt V (G.redPt2 h V hV) := (h V hV).1.choose_spec.1
  rw [parts_lemma4] at h1
  have := congrArg (PlaceMapAlgEquiv e) ((h V hV).2 _ _ h1 h2)
  rwa [placeMapAlgEquiv_apply_symm_apply] at this

theorem parts_lemma6 (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (h : G.DegreeOnePlaceReductionUnique) (D : HDiv E F) :
    (GoodReductionCompEquiv G e).redDiv2 (parts_lemma8 G e h) D =
      DivisorCongr e (G.redDiv2 h D) := by
  have key : (GoodReductionCompEquiv G e).redDiv2 (parts_lemma8 G e h) =
      (DivisorCongr e).toAddMonoidHom.comp (G.redDiv2 h) := by
    apply Finsupp.addHom_ext
    intro V n
    simp only [GoodRed.redDiv2, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply_single,
      AddEquiv.coe_toAddMonoidHom]
    by_cases hV : V.deg = 1
    · rw [dif_pos hV, dif_pos hV, Finsupp.singleAddHom_apply, Finsupp.singleAddHom_apply,
        parts_lemma7, divisorCongr_single]
    · rw [dif_neg hV, dif_neg hV, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  rw [key]; rfl

end G
end PadicSections
