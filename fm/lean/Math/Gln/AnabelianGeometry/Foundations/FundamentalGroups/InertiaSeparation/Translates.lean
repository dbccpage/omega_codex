import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.PlacesUnder

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S S' : Set (HPlace k L)}

theorem ptTwSep_tr_mul (a b : towerGaloisGroup₂ k L A l S) (X : towerPlace k L A l S) :
    towerPlaceTranslate (a * b) X = towerPlaceTranslate a (towerPlaceTranslate b X) := by
  apply Subtype.ext
  ext x
  show (a * b).symm x ∈ X.1 ↔ b.symm (a.symm x) ∈ X.1
  rfl

theorem ptTwSep_tr_stab {s : towerGaloisGroup₂ k L A l S} {X : towerPlace k L A l S} (hs : s ∈ twStab X) :
    towerPlaceTranslate s X = X := by
  apply Subtype.ext
  ext x
  show s.symm x ∈ X.1 ↔ x ∈ X.1
  have := hs (s.symm x)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem ptTwSep_tr_symm (h : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    towerPlaceTranslate h.symm (towerPlaceTranslate h W) = W := by
  apply Subtype.ext
  ext x
  show h.symm (h.symm.symm x) ∈ W.1 ↔ x ∈ W.1
  rw [AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

theorem ptTwSep_under_below {X : towerPlace k L A l S} {W' : towerPlace k L A l S'}
    (hU : ptTwSepUnder X W') :
    W'.1.comap (algebraMap L _) = X.1.comap (algebraMap L _) := by
  ext y
  exact hU (algebraMap L _ y) (algebraMap L _ y)
    ((IntermediateField.coe_algebraMap_apply (S := twT k L A l S') y).trans
      (IntermediateField.coe_algebraMap_apply (S := twT k L A l S) y).symm)

end G
end PadicSections

end
