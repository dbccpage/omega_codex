import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.Translates
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.Stabilisers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S S' : Set (HPlace k L)}
  (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l S') (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S)

theorem ptTwSep_decomp (hb : twBase k L A l) (hle : twT k L A l S ≤ twT k L A l S')
    (hrest : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l S') : A))
    {Wc : towerPlace k L A l S'} {W : towerPlace k L A l S}
    (hbel : W.1.comap (algebraMap L _) = Wc.1.comap (algebraMap L _)) :
    ∃ (h : towerGaloisGroup₂ k L A l S) (X : towerPlace k L A l S), ptTwSepUnder X Wc ∧ W = towerPlaceTranslate h X := by
  obtain ⟨W', hW'⟩ := exists_towerPlace_extending (S := S) (S' := S') hle W
  have hU : ptTwSepUnder W W' := hW'
  have hb' : W'.1.comap (algebraMap L _) = Wc.1.comap (algebraMap L _) :=
    (ptTwSep_under_below hU).trans hbel
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S' hb W' Wc hb'
  have hWc : Wc = towerPlaceTranslate g W' := towerPlaceTranslate_of_trans W' Wc g hg
  have hr : ptTwSepRes g (eb ((e.symm g : D.E) : DatumQuotientGroup D)) := fun y y' hy => by
    have := hrest (e.symm g) y y' hy
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨(eb ((e.symm g : D.E) : DatumQuotientGroup D)).symm, towerPlaceTranslate (eb ((e.symm g : D.E) : DatumQuotientGroup D)) W,
    ?_, (ptTwSep_tr_symm _ W).symm⟩
  rw [hWc]
  exact ptTwSep_tr_under hle hU hr

end G
end PadicSections

end
