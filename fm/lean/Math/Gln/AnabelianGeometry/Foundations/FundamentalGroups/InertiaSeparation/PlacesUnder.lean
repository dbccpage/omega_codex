import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def ptTwSepUnder {S S' : Set (HPlace k L)} (X : towerPlace k L A l S) (W' : towerPlace k L A l S') : Prop :=
  ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) → (y' ∈ W'.1 ↔ y ∈ X.1)

def ptTwSepRes {S S' : Set (HPlace k L)} (g' : towerGaloisGroup₂ k L A l S') (g : towerGaloisGroup₂ k L A l S) : Prop :=
  ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
    ((g' y' : twT k L A l S') : A) = ((g y : twT k L A l S) : A)

variable {S S' : Set (HPlace k L)}

theorem ptTwSep_under_unique (hle : twT k L A l S ≤ twT k L A l S') {X X' : towerPlace k L A l S}
    {W' : towerPlace k L A l S'} (h1 : ptTwSepUnder X W') (h2 : ptTwSepUnder X' W') : X = X' := by
  apply Subtype.ext
  ext y
  exact (h1 y ⟨(y : A), hle y.2⟩ rfl).symm.trans (h2 y ⟨(y : A), hle y.2⟩ rfl)

theorem ptTwSep_res_symm (hle : twT k L A l S ≤ twT k L A l S') {g' : towerGaloisGroup₂ k L A l S'}
    {g : towerGaloisGroup₂ k L A l S} (h : ptTwSepRes g' g) : ptTwSepRes g'.symm g.symm := by
  intro y y' hy
  have e : g' ⟨((g.symm y : twT k L A l S) : A), hle (g.symm y).2⟩ = y' := by
    apply Subtype.ext
    rw [h (g.symm y) _ rfl, AlgEquiv.apply_symm_apply, hy]
  rw [← e, AlgEquiv.symm_apply_apply]

theorem ptTwSep_stab_of_res (hle : twT k L A l S ≤ twT k L A l S') {X : towerPlace k L A l S}
    {W' : towerPlace k L A l S'} (hU : ptTwSepUnder X W') {g' : towerGaloisGroup₂ k L A l S'} {g : towerGaloisGroup₂ k L A l S}
    (hg' : g' ∈ twStab W') (hr : ptTwSepRes g' g) : g ∈ twStab X := by
  intro a
  have h1 := hU (g a) (g' ⟨(a : A), hle a.2⟩) (hr a _ rfl)
  have h2 := hU a ⟨(a : A), hle a.2⟩ rfl
  exact h1.symm.trans ((hg' _).trans h2)

theorem ptTwSep_tr_under (hle : twT k L A l S ≤ twT k L A l S') {X : towerPlace k L A l S}
    {W' : towerPlace k L A l S'} (hU : ptTwSepUnder X W') {g' : towerGaloisGroup₂ k L A l S'} {g : towerGaloisGroup₂ k L A l S}
    (hr : ptTwSepRes g' g) : ptTwSepUnder (towerPlaceTranslate g X) (towerPlaceTranslate g' W') := by
  intro y y' hy
  rw [towerPlaceTranslate_mem, towerPlaceTranslate_mem]
  exact hU _ _ (ptTwSep_res_symm hle hr y y' hy)

end G
end PadicSections

end
