import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.SectionFamily

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem lift_section_of_restriction_continuity (hRes : GenericPointIsoRestriction) (hFun : GenericPointIsFunctionField)
    (hCont : PlaceFixingLiftContinuity) (hSR : CRdSixC2SecResStmt) : TameSectionsThroughLifts := by
  intro H k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l x z W Wc D e hr eb O _ G io R hctx c ep hep
  have hctx0 := hctx
  obtain ⟨hB, hAA, hAlg, hD, -, hio, -, -, -, -⟩ := hctx0
  obtain ⟨⟨hk, -, hL, hA, hLA, hl, hlk, -⟩, -, -, -, -, -⟩ := hD
  have hExt : TowerAutomorphismExtension := H.2.2.1
  have hPt : TowerPlacesOverPoints := H.2.2.2.2.2.2.2.1
  have hRestrictedSeriesSubalgebra := hRes H k L A F AA l x z W Wc D e hr eb O G io R hctx
  obtain ⟨ka, hka, hF1, hF2⟩ := hSR H k L A F AA l x z W Wc D e hr eb O G io R hctx c ep hep
  have hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤ := hB.2.2.2.2.2.2
  have hlA : (l : A) ≠ 0 := by
    rw [← map_natCast (algebraMap k A) l]; exact (map_ne_zero _).2 hlk
  have hbA : twBase A F AA l := ⟨hA, hFun k L A F hB, hAA, hAlg, hl, hlA⟩
  have hbk : twBase k L A l := ⟨hk, hL, hA, hLA, hl, hlk⟩
  have hstab : ∀ Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      ¬ twOverSet A F (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) _ Wx.1 → twStab Wx = ⊥ :=
    fun Wx hn => (towerUnramifiedOutside_holds A F AA l _ hbA).2.1 Wx hn
  have hPtI := hPt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio
  haveI : IsGalois L (twT k L A l (∅ : Set (HPlace k L))) := isGalois_proLTower k L A l _
  refine ⟨ka, hka, fun x0 => ?_, fun Q ph hph => ?_⟩
  · obtain ⟨V0, Wx, hV0, hWx⟩ := exists_towerPlace_over_constant_point (fun V => (hPtI.2 V).1) x0
    have hn := not_twOverSet_of_comap_eq hio hV0 hWx
    exact section_family_of_twStab_eq_bot hF hAlg hio hRestrictedSeriesSubalgebra (hstab Wx hn)
      (hCont k L A F AA l hB hAA hAlg hl hlk Wx hn)
      (fun _ => 1) (fun _ _ => (mul_one 1).symm) (fun _ _ _ _ _ => rfl)
      (fun si => exists_isPairLift_keeps_place hExt hPt hB hAA hAlg hl hlk hio hWx si)
      (hF1 x0 V0 Wx hV0 hWx)
  · obtain ⟨xi, hxi, hxik⟩ := exists_ringHom_eq_frobenius_symm_pow hk hph
    obtain ⟨Wx, hWx0⟩ := (hPtI.1 xi hxik).1
    have hWx : ∀ y, Wx.1.valuation (io y - algebraMap F _ (algebraMap A F
        (((ph.symm y : twT k L A l (∅ : Set (HPlace k L))) : A) ^ Q))) < 1 := fun y => by
      rw [← hxi]; exact hWx0 y
    have hn := not_twOverSet_generic_of_over_frobenius_graph hL hio hph hWx
    obtain ⟨a, ha, hT⟩ := section_family_of_twStab_eq_bot hF hAlg hio hRestrictedSeriesSubalgebra (hstab Wx hn)
      (hCont k L A F AA l hB hAA hAlg hl hlk Wx hn)
      (FrobeniusConjRestrict ph hph.2.2.1) (frobeniusConjRestrict_mul ph hph.2.2.1)
      (fun V O' hO' ta hta => by
        show DeckConjugation ph hph.2.2.1 (AlgEquiv.restrictNormalHom _ ta) = 1
        rw [restrict_twT_trivial_of_keeps_valuationRing hbk hO' hta]
        ext y
        simp [DeckConjugation])
      (fun si => exists_isPairLift_frobeniusConjRestrict_stabilizing hExt hPt hB hAA hAlg hl hlk hio hph hWx si)
      (hF2 Q ph hph Wx hWx)
    refine ⟨a, fun si g g' hg hgg' => ?_, hT⟩
    have e1 : g = AlgEquiv.restrictNormalHom _ si :=
      cntRes_unique hg (frobeniusConjRestrict_res ph hph.2.2.1 si)
    have e2 := deckConjugation_uniq ph hph.2.2.1 g g' hgg'
    rw [e2, e1]
    exact ha si

end G
end PadicSections

end
