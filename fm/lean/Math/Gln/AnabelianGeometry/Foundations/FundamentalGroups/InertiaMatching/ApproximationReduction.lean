import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G

open B

def PlaceRestrictionProper : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (W : fullTowerPlace k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤

def DiscreteValuationSubringMaximal : Prop :=
  ∀ (F : Type) [Field F] (V V' : ValuationSubring F) (t : F), V.valuation t < 1 →
    (∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) →
    (∀ f : F, f ≠ 0 → ∃ m : ℤ, V.valuation f = V.valuation t ^ m) →
    V' ≠ ⊤ → V ≤ V' → V = V'

def TwoValuationsApproximation : Prop :=
  ∀ (F : Type) [Field F] (V V' : ValuationSubring F) (t a b : F), t ≠ 0 → V.valuation t < 1 →
    (∀ x : F, V.valuation x < 1 → V.valuation x ≤ V.valuation t) →
    a ∈ V → a ∉ V' → b ∈ V' → b ∉ V →
    ∃ f : F, f ≠ 0 ∧ V.valuation f = V.valuation t ∧ f ∈ V' ∧ f⁻¹ ∈ V'

theorem layerTwoPlaceApproximation_one {F : Type} [Field F] (U : ValuationSubring F) {x : F} (hx : x ≠ 0)
    (h1 : x ∈ U) (h2 : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have u : IsUnit (⟨x, h1⟩ : U) :=
    ⟨⟨⟨x, h1⟩, ⟨x⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hx), Subtype.ext (inv_mul_cancel₀ hx)⟩, rfl⟩
  exact (U.valuation_eq_one_iff _).1 u

theorem layerTwoPlaceApproximation_ord (hF : LayersAreFunFields) (hT : PlaceRestrictionProper) {p l : ℕ} {k L A : Type}
    [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hs : fullTowerHypotheses p l k L A)
    (W : fullTowerPlace k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) :
    ∃ t : fixedLayer H, (W.1.comap (fixedLayer H).val.toRingHom).valuation t < 1 ∧
      (∀ a : fixedLayer H, (W.1.comap (fixedLayer H).val.toRingHom).valuation a < 1 →
        (W.1.comap (fixedLayer H).val.toRingHom).valuation a ≤
          (W.1.comap (fixedLayer H).val.toRingHom).valuation t) ∧
      ∀ f : fixedLayer H, f ≠ 0 → ∃ m : ℤ, (W.1.comap (fixedLayer H).val.toRingHom).valuation f =
        (W.1.comap (fixedLayer H).val.toRingHom).valuation t ^ m := by
  obtain ⟨hac, hff⟩ := hF p l k L A hp hl hlp hs H hH
  haveI := hac
  have hk : ∀ c : fullTowerLayerConstants (fixedLayer H),
      algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈ W.1.comap (fixedLayer H).val.toRingHom := by
    rintro ⟨x, c, rfl⟩
    exact W.2.2 c
  let V : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) := ⟨_, hk, hT p l k L A hp hl hlp hs W H hH⟩
  obtain ⟨hu, hd⟩ := PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hff
  obtain ⟨t, ht⟩ := hu V
  refine ⟨t, ht.1, ht.2, fun f hf => ?_⟩
  obtain ⟨D, hD⟩ := hd f hf
  exact ⟨D V, hD V t ht⟩

theorem layerTwoPlaceApproximation_of (hF : LayersAreFunFields) (hT : PlaceRestrictionProper) (hI : DiscreteValuationSubringMaximal)
    (hX : TwoValuationsApproximation) : LayerTwoPlaceApproximation := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs W W' H hH hd
  set V := W.1.comap (fixedLayer H).val.toRingHom with hV
  set V' := W'.1.comap (fixedLayer H).val.toRingHom with hV'
  obtain ⟨t, ht1, htm, hto⟩ := layerTwoPlaceApproximation_ord hF hT hp hl hlp hs W H hH
  obtain ⟨t', ht1', htm', hto'⟩ := layerTwoPlaceApproximation_ord hF hT hp hl hlp hs W' H hH
  have hVt : V ≠ ⊤ := hT p l k L A hp hl hlp hs W H hH
  have hVt' : V' ≠ ⊤ := hT p l k L A hp hl hlp hs W' H hH
  have hn1 : ¬ V ≤ V' := fun h => hd (hI _ V V' t ht1 htm hto hVt' h)
  have hn2 : ¬ V' ≤ V := fun h => hd (hI _ V' V t' ht1' htm' hto' hVt h).symm
  obtain ⟨a, haV, haV'⟩ := Set.not_subset.1 hn1
  obtain ⟨b, hbV', hbV⟩ := Set.not_subset.1 hn2
  have ht0 : t ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x : fixedLayer H, x ∉ V := by
      by_contra hc
      push_neg at hc
      exact hVt (eq_top_iff.2 fun x _ => hc x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
    have hlt : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      have h1 : 1 < V.valuation x := by
        by_contra h; push_neg at h; exact hx ((V.valuation_le_one_iff x).1 h)
      exact inv_lt_one_of_one_lt₀ h1
    have := htm _ hlt
    rw [h0, map_zero, le_zero_iff, map_inv₀, inv_eq_zero] at this
    exact hx0 ((Valuation.zero_iff _).1 this)
  obtain ⟨f, hf0, hfv, hf1, hf2⟩ := hX _ V V' t a b ht0 ht1 htm haV haV' hbV' hbV
  refine ⟨f, hf0, ⟨t, ht1, htm, by rw [hfv, zpow_one]⟩, ?_⟩
  have hfM : (f : maximalProLExtension k L A l) ≠ 0 := fun h => hf0 (by simpa using h)
  apply layerTwoPlaceApproximation_one W'.1 hfM hf1
  have : ((f⁻¹ : fixedLayer H) : maximalProLExtension k L A l) = (f : maximalProLExtension k L A l)⁻¹ := by simp
  rw [← this]
  exact hf2

end G
end PadicSections

end
