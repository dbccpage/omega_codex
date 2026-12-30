import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.GaussRing
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.RamifiedPlaceCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kummer_step_of_hurwitz_restrict_sep (hT : KummerCoverHurwitzFormula) (hPl : KummerReductionRestricts) (hSep : KummerReductionSeparatesPlaces)
    (hRP : Api_RedPlace5G.{0}) (hRU : Api_RedUnit5G.{0}) (hRPr : ReductionKeepsPrincipal.{0}) :
    KummerStepGoodReduction := by
  intro E _ O F _ _ Fb _ _ S l hE hl hl0 R f hf hU hnp F' _ _ _ _ y hy hyF Fb' _ _ _ _ yb hyb hyFb
  obtain ⟨G', hND, hcom, huniq, hred, hyA, hyred, hFD, hFr, hFbD, hFbr⟩ :=
    kummerGaussReduction_good kummerExtensionDegree_holds kummerGaussRingUnique_holds (kummer_hurwitz_of_tower_hurwitz hT) hRU reductionKeepsNonDivisibleCount_holds hE hl hl0 R f hf
      hU hnp y hy hyF yb hyb hyFb
  haveI : IsAlgClosed E := hE.1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.1
  have hG := isClosedEquicharValuedField_iff_closedRankOne.mp hE
  have hall : AllDegOne E F := (CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1
  have hall' : AllDegOne E F' := (CBaseT_base E F' G'.fun_F).2.2.2.2.2.1
  have hRP' := hRP E O F' Fb' hG inferInstance G' hND
  have hd' := reduction_degreeZero_holds.{0} E O F' Fb' G' hRP' hall'
  have hp' := hRPr E O F' Fb' hG inferInstance G' hND hRP' hall'
  have hres0 : R.Gr.res ⟨f, hf⟩ ≠ 0 := by
    intro h0; exact hnp ⟨0, by rw [h0, zero_pow hl.ne_zero]⟩
  have hval1 : R.Gr.A.valuation f = 1 := by
    have h1 : R.Gr.A.valuation f ≤ 1 := (R.Gr.A.valuation_le_one_iff _).2 hf
    have h2 : ¬ R.Gr.A.valuation f < 1 := fun h => hres0 ((R.Gr.res_eq_zero ⟨f, hf⟩).2 h)
    exact le_antisymm h1 (not_lt.1 h2)
  have hyFb' : IntermediateField.adjoin Fb ({G'.red y} : Set Fb') = ⊤ := by rw [hyred]; exact hyFb
  have hrest : ∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F),
      P.1 = P'.1.comap (algebraMap F F') → G'.RedAt P' W' →
      ∃ W, R.Gr.RedAt P W ∧ W'.1.comap (algebraMap Fb Fb') = W.1 := by
    intro P' W' P hP hR
    obtain ⟨⟨W₀, hW₀, -⟩, -⟩ := R.h P (hall P)
    exact ⟨W₀, hW₀, hPl E O F Fb F' l Fb' hE hl hl0 R.Gr R.nd f y hf hval1 hy hyF hFr G' hND
      hyA hyFb' hFbr hcom hred P P' W₀ W' hP.symm hW₀ hR⟩
  have hfin : (PlacesOverSet (K := E) (F' := F') S).Finite := by
    have e : PlacesOverSet (K := E) (F' := F') S =
        ⋃ P ∈ S, {P' : HPlace E F' | P'.1.comap (algebraMap F F') = P.1} := by
      ext P'; simp [PlacesOverSet]
    have hl0E : (l : E) ≠ 0 := by
      intro h; apply hl0
      rw [ringChar.spec] at h ⊢
      rwa [← hE.2.2.2.2]
    exact kummerFinitePlacesOverFinset_of_hurwitz hT E F F' S l y f hE.1 hl hl0E R.Gr.fun_F R.fin hU
      (not_exists_pow_eq_of_residue_not_pow R.Gr.A R.Gr.res l hl.ne_zero f hf hnp) hy hyF
  have hinj : ∀ P₁ ∈ PlacesOverSet (K := E) (F' := F') S, ∀ P₂ ∈ PlacesOverSet (K := E) (F' := F') S,
      ∀ W' : HPlace (IsLocalRing.ResidueField O) Fb', G'.RedAt P₁ W' → G'.RedAt P₂ W' →
        P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ W' h₁ h₂
    obtain ⟨Q₁, hQ₁, e₁⟩ := hP₁
    obtain ⟨Q₂, hQ₂, e₂⟩ := hP₂
    obtain ⟨W₁, hW₁, c₁⟩ := hrest P₁ W' Q₁ e₁.symm h₁
    obtain ⟨W₂, hW₂, c₂⟩ := hrest P₂ W' Q₂ e₂.symm h₂
    have hW : W₁ = W₂ := Subtype.ext (c₁.symm.trans c₂)
    have hQ : Q₁ = Q₂ := R.inj Q₁ hQ₁ Q₂ hQ₂ W₁ hW₁ (hW ▸ hW₂)
    subst hQ
    exact hSep E O F Fb S l hE hl hl0 R f hf hU hnp F' y hy hyF Fb' yb hyb hyFb G' hND hRP'
      hcom huniq hred hyred Q₁ hQ₁ P₁ P₂ W' e₁ e₂ h₁ h₂
  refine ⟨⟨G', hND, hRP', hd', hp', hfin, hinj⟩, hcom, ?_, huniq, hred, hyred⟩
  intro P' W' P W hP hW hR
  obtain ⟨W₀, hW₀, c⟩ := hrest P' W' P hP hR
  have : W = W₀ := Subtype.ext (hW.trans c)
  exact this ▸ hW₀

end G
end PadicSections
