import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.ReducedAutomorphism

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def PlaceComapOfSurjective {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) (τ : L →+* L)
    (hτ : ∀ c : K, τ (algebraMap K L c) = algebraMap K L c) (hs : Function.Surjective τ) :
    HPlace K L :=
  ⟨Q.1.comap τ, fun c => by
    change τ (algebraMap K L c) ∈ Q.1
    rw [hτ]; exact Q.2.1 c, fun h => Q.2.2 (by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := hs x
      have : y ∈ Q.1.comap τ := by rw [h]; trivial
      exact this)⟩

theorem placeComapOfSurjective_mem {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L)
    (τ : L →+* L) (hτ : ∀ c : K, τ (algebraMap K L c) = algebraMap K L c)
    (hs : Function.Surjective τ) (x : L) : x ∈ (PlaceComapOfSurjective Q τ hτ hs).1 ↔ τ x ∈ Q.1 :=
  Iff.rfl

variable {E : Type} [Field E] {O : ValuationSubring E} {F' : Type} [Field F'] [Algebra E F']
  {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']

theorem redAt_placeComapSurjective (G : GoodRed E O F' Fb') (σ : F' ≃+* F')
    (hA : ∀ x, σ x ∈ G.A ↔ x ∈ G.A) (hσc : ∀ c : E, σ (algebraMap E F' c) = algebraMap E F' c)
    (hbc : ∀ c : IsLocalRing.ResidueField O, InducedAutOnReduction G σ hA
      (algebraMap (IsLocalRing.ResidueField O) Fb' c) = algebraMap (IsLocalRing.ResidueField O) Fb' c)
    (V : HPlace E F') (W : HPlace (IsLocalRing.ResidueField O) Fb') (h : G.RedAt V W) :
    G.RedAt (PlaceComapOfSurjective V σ.toRingHom hσc σ.surjective)
      (PlaceComapOfSurjective W (InducedAutOnReduction G σ hA) hbc (inducedAutOnReduction_surj G σ hA)) := by
  obtain ⟨g, hgA, hgV, hgW⟩ := h
  have hσs : ∀ c : E, σ.symm (algebraMap E F' c) = algebraMap E F' c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσc]
  have hh : σ.symm g ∈ G.A := (hA _).1 (by simpa using hgA)
  refine ⟨σ.symm g, hh, fun V' hV' => ?_, ?_⟩
  · set V'' := PlaceComapOfSurjective V' σ.symm.toRingHom hσs σ.symm.surjective
    have hne : V'' ≠ V := by
      intro heq
      apply hV'
      apply Subtype.ext
      ext x
      change x ∈ V'.1 ↔ σ x ∈ V.1
      constructor
      · intro hx
        have : σ.symm (σ x) ∈ V'.1 := by simpa using hx
        have h2 : σ x ∈ V''.1 := this
        rw [heq] at h2; exact h2
      · intro hx
        have h2 : σ x ∈ V''.1 := by rw [heq]; exact hx
        have h3 : σ.symm (σ x) ∈ V'.1 := h2
        simpa using h3
    have := hgV V'' hne
    exact this
  · rw [placeComapOfSurjective_mem, inducedAutOnReduction_red G σ hA hh]
    simpa using hgW

end G
end PadicSections
