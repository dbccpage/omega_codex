import Gln.AnabelianGeometry.PadicSection.Composition.Index
import Gln.AnabelianGeometry.PadicSection.Composition.FixedPlaces

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection
open SectionsAndComplements.FunctionField₂ Curve Curve.SectionFixedPlaces

variable (resolution : ResolutionStep) (excision : ExcisionStep) (convolution : MiddleConvolutionStep)
  (lichtenbaum : RoquetteLichtenbaumConsequence) (stix : StixIndexTheorem) (count : CountStep) (point : PointStep)
  {p : ℕ} [Fact p.Prime] {X : Curve p} {S : X.Cover}

include excision convolution stix count

theorem SectionChernClassIndex.killsChernClass (hp : 5 ≤ p) (hX : X.HasResolution)
    (hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p) (hS : X.IsSection S) {z : ValuationSubring X.Ω}
    (hz : X.IsRational ⊥ z) : X.KillsChernClass p S z := by
  obtain ⟨Z₀, y, hZ₀, hc, hz₀, hy⟩ := convolution p X z hp hζ hz
  refine count p X S Z₀ z y hp hζ hS hz (excision p X hp hX) (fun l hl hl₂ hlp => ?_) hZ₀ hc hz₀ hy
  exact neighbourhoodsPrimeTo_of_covers hS fun Y _ S' _ => stix p _ l S' hl hl₂ hlp

include lichtenbaum

theorem SectionChernClassIndex.indexPrimeTo (hp : 5 ≤ p) (hX : X.HasResolution) (hS : X.IsSection S) :
    X.IndexPrimeTo p ⊥ := by
  have hp₀ : p ≠ 0 := by omega
  wlog hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p generalizing X
  · obtain ⟨K, hK, _, hd, ζ, hζK, hζ⟩ := exists_cyclotomic X (Fact.out : p.Prime)
    obtain ⟨S', -, hS'⟩ := hS.cover bot_le hK (bot_sup_eq K).symm
    exact indexPrimeTo_of_constants Fact.out hK hd <|
      this (hX.cover (hK.trans X.geometric_le_universalCover)) hS'
        (exists_isPrimitiveRoot_cover hp₀ hζK hζ)
  obtain ⟨ζ, hζ⟩ := hζ
  refine lichtenbaum p X S (by omega) hS fun K hK _ z hz => ?_
  have hU := hK.trans X.geometric_le_universalCover
  obtain ⟨S', e, hS'⟩ := hS.cover bot_le hK (bot_sup_eq K).symm
  obtain ⟨f, hf, hD⟩ := SectionChernClassIndex.killsChernClass excision convolution stix count hp (hX.cover hU)
    (exists_isPrimitiveRoot_cover hp₀ (algebraMap_mem_cover K ζ)
      (hζ.map_of_injective (algebraMap X.k X.Ω).injective)) hS' (z := z)
    (by rwa [isRational_cover, ofCover_bot])
  rw [hasDivisorMod_cover hU, fibre_cover, ofCover_bot] at hD
  exact ⟨f, e ▸ mem_ofCover.2 hf, hD⟩

include resolution point

theorem goodReductionForm_of_steps : GoodReductionForm := by
  intro p _ k F _ _ _ _ _ hp hF hg hv
  let X : Curve p := { k, F, Ω := AlgebraicClosure F, isCurve := hF, two_le_genus := hg }
  have hU : unr k F ∅ = X.universalCover := by
    simp only [unr, Set.mem_empty_iff_false, not_false_eq_true, true_and]
    rfl
  refine existsUnique_fixed_place (X := X) (fun S hS => point p X S hp hS ?_) (unr k F ∅) hU
  exact neighbourhoodsPrimeTo_of_covers hS fun Y _ _ hY =>
    SectionChernClassIndex.indexPrimeTo excision convolution lichtenbaum stix count hp
      ((resolution p X hp hv).cover hY)

end MainClauses.AnabelianReciprocity.PadicSection
