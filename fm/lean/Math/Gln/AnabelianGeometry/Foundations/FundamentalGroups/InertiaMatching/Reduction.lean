import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open B

def StabilizerTrivialOnResidue : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (g : fullTowerGaloisGroup k L A l) (W : fullTowerPlace k L A l), g ∈ twStab W →
      ∀ a ∈ W.1, W.1.valuation (g a - a) < 1

def PlacesSeparatedByLayer : Prop :=
  ∀ (l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (W W' : fullTowerPlace k L A l), W ≠ W' →
    ∃ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) ∧
      W.1.comap (fixedLayer H).val.toRingHom ≠ W'.1.comap (fixedLayer H).val.toRingHom

def KummerStabilizerNonInertiaElement : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (W W' : fullTowerPlace k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      W.1.comap (fixedLayer H).val.toRingHom ≠ W'.1.comap (fixedLayer H).val.toRingHom →
      ∃ g : fullTowerGaloisGroup k L A l, g ∈ twStab W ∧
        ¬ (g ∈ twStab W' ∧ ∀ b ∈ W'.1, W'.1.valuation (g b - b) < 1)

def PlaceStabilizerInjective : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ W W' : fullTowerPlace k L A l, twStab W = twStab W' → W = W'

def PlaceMatchingOfInertia : Prop :=
  ∀ (l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l),
    (∀ W W' : fullTowerPlace k L A l, twStab W = twStab W' → W = W') →
    (∀ W W' : fullTowerPlace k' L' A' l, twStab W = twStab W' → W = W') →
    fullTowerPreservesInertia al → ∃ be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l, matchesPlacesByInertia al be

theorem placeStabilizerInjective_of (hR : StabilizerTrivialOnResidue) (hS : PlacesSeparatedByLayer) (hK : KummerStabilizerNonInertiaElement) : PlaceStabilizerInjective := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs W W' hI
  by_contra hne
  obtain ⟨H, hH, hd⟩ := hS l k L A W W' hne
  obtain ⟨g, hgW, hnot⟩ := hK p l k L A hp hl hlp hs W W' H hH hd
  have hg' : g ∈ twStab W' := hI ▸ hgW
  exact hnot ⟨hg', hR p l k L A hp hl hlp hs g W' hg'⟩

theorem placesMatchedByInertia_of (hI : PlaceStabilizerInjective) (hM : PlaceMatchingOfInertia) : PlacesMatchedByInertia := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al h
  obtain ⟨hp, hl, hlp, h1, h2, hi, -⟩ := h
  exact hM l k L A k' L' A' al (hI p l k L A hp hl hlp h1) (hI p l k' L' A' hp hl hlp h2) hi

theorem placesMatchedByInertia_of_leaves (hR : StabilizerTrivialOnResidue) (hS : PlacesSeparatedByLayer) (hK : KummerStabilizerNonInertiaElement)
    (hM : PlaceMatchingOfInertia) : PlacesMatchedByInertia :=
  placesMatchedByInertia_of (placeStabilizerInjective_of hR hS hK) hM

end G
end PadicSections

end
