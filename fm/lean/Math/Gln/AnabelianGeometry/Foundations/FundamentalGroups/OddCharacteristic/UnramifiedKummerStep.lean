import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerPlaces
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.UnramifiedValues
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

set_option maxHeartbeats 1000000 in
theorem kummerStepUnramifiedOrder_holds :
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A], p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : fixedLayer H) (w : maximalProLExtension k L A l), w ^ l = (f : maximalProLExtension k L A l) → ∀ (W : fullTowerPlace k L A l) (m₀ : ℤ),
      HasOrderAtValuationSubring (W.1.comap (fixedLayer H).val.toRingHom) f ((l : ℤ) * m₀) →
      HasOrderAtValuationSubring (W.1.comap (fixedLayer (stabilizerIn₂ H w)).val.toRingHom)
        (⟨w, mem_fixedField_stabilizer H w⟩ : fixedLayer (stabilizerIn₂ H w)) m₀ := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH f w hw W m₀ hord
  have hle : fixedLayer H ≤ fixedLayer (stabilizerIn₂ H w) := fixedField_le_fixedField_stabilizer H w
  let _ := upperLayerAlgebra hle
  let _ := upperLayerConstantsAlgebra hle
  have := isScalarTower_constants_layers hle
  obtain ⟨hac, hFF⟩ := layersAreFunFields_holds p l k L A hp hl hlp hs H hH
  have := hac
  have : CharP k p := hs.2.1
  have hl0 : (l : k) ≠ 0 := by
    intro h0
    have hd := (CharP.cast_eq_zero_iff k p l).1 h0
    exact hlp (((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm)
  have hlk : (l : fullTowerLayerConstants (fixedLayer H)) ≠ 0 := by
    intro h0
    have h1 : (l : fixedLayer H) = 0 := by
      rw [← map_natCast (algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) l, h0, map_zero]
    have h2 : ((algebraMap L (fixedLayer H)).comp (algebraMap k L)) (l : k) = 0 := by
      rw [map_natCast]; exact h1
    exact hl0 ((map_eq_zero _).1 h2)
  have hwm := mem_fixedField_stabilizer H w
  have hdn := comap_place_contains_constants_ne_top hs.2.2.2.2.1 H W
  obtain ⟨VP, hVP⟩ : ∃ VP : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H),
      VP.1 = W.1.comap (fixedLayer H).val.toRingHom :=
    ⟨⟨W.1.comap (fixedLayer H).val.toRingHom, hdn.1, hdn.2⟩, rfl⟩
  obtain ⟨t, ht1, ht2, hft⟩ := hord
  rw [← hVP] at ht1 ht2 hft
  have htu : IsUnif VP t := ⟨ht1, ht2⟩
  have ht0 : t ≠ 0 := ne_zero_of_isUnif₃ htu
  have hval : ∀ c : fixedLayer H, c ≠ 0 → ∃ n : ℤ, VP.1.valuation c = VP.1.valuation t ^ n := by
    intro c hc
    obtain ⟨Dc, hDc⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hFF).2 c hc
    exact ⟨Dc VP, hDc VP t htu⟩
  have hE := (kummerStepLayer_holds p l k L A hp hl hlp hs H hH 1 w f (by rw [pow_one]; exact hw)).2
  have hgen := adjoin_root_eq_top₂ hle w hwm hE
  have hy : (⟨w, hwm⟩ : fixedLayer (stabilizerIn₂ H w)) ^ l =
      algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H w)) f :=
    Subtype.ext (by show (w : maximalProLExtension k L A l) ^ l = (f : maximalProLExtension k L A l); exact hw)
  have hW : ∀ a : fixedLayer H, algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H w)) a ∈
      W.1.comap (fixedLayer (stabilizerIn₂ H w)).val.toRingHom ↔ a ∈ VP.1 :=
    fun a => by rw [hVP]; exact Iff.rfl
  have hvals := exists_valuation_eq_zpow_of_dvd_order (k := fullTowerLayerConstants (fixedLayer H)) (F := fixedLayer H)
    (F₁ := fixedLayer (stabilizerIn₂ H w)) hl.ne_zero hlk f ⟨w, hwm⟩ hy hgen VP (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFF VP) t htu
    hval m₀ hft (W.1.comap (fixedLayer (stabilizerIn₂ H w)).val.toRingHom) hW
  obtain ⟨t', ht'⟩ : ∃ t', t' = algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H w)) t := ⟨_, rfl⟩
  obtain ⟨Wr, hWd⟩ : ∃ Wr, Wr = W.1.comap (fixedLayer (stabilizerIn₂ H w)).val.toRingHom := ⟨_, rfl⟩
  rw [← hWd] at hW hvals ⊢
  rw [← ht'] at hvals
  have htW : Wr.valuation t' < 1 := by rw [ht']; exact (valuation_lt_one_iff_algebraMap hW t).1 ht1
  have htW0 : Wr.valuation t' ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by rw [ht']; exact (map_ne_zero _).2 ht0)
  have hpos : 0 < Wr.valuation t' := zero_lt_iff.2 htW0
  refine ⟨t', htW, fun a ha => ?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨n, hn⟩ := hvals a ha0
    rw [hn] at ha ⊢
    have h1 : 0 < n := by
      have : Wr.valuation t' ^ n < Wr.valuation t' ^ (0 : ℤ) := by rwa [zpow_zero]
      exact (zpow_lt_zpow_iff_right_of_lt_one₀ hpos htW).1 this
    calc Wr.valuation t' ^ n ≤ Wr.valuation t' ^ (1 : ℤ) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ hpos htW).2 h1
      _ = _ := zpow_one _
  · have hw0 : (⟨w, hwm⟩ : fixedLayer (stabilizerIn₂ H w)) ≠ 0 := by
      intro h0
      have hf0 : f = 0 := by
        apply Subtype.ext
        have : (w : maximalProLExtension k L A l) = 0 := congrArg Subtype.val h0
        rw [← hw, this, zero_pow hl.ne_zero]; rfl
      have hvt : VP.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
      apply zpow_ne_zero ((l : ℤ) * m₀) hvt
      rw [← hft, hf0, map_zero]
    obtain ⟨n, hn⟩ := hvals _ hw0
    have e1 : Wr.valuation (algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H w)) f) =
        Wr.valuation t' ^ ((l : ℤ) * m₀) := by rw [ht']; exact valuation_algebraMap_eq_zpow hW ht0 hft
    have e2 : Wr.valuation (algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H w)) f) =
        Wr.valuation t' ^ (n * l) := by
      rw [← hy, map_pow, hn, ← zpow_natCast, ← zpow_mul]
    have e3 := zpow_injective_of_lt_one htW0 htW (e2.symm.trans e1)
    have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have : n = m₀ := by
      have : n * l = m₀ * l := by rw [e3]; ring
      exact mul_right_cancel₀ hl' this
    show Wr.valuation (⟨w, hwm⟩ : fixedLayer (stabilizerIn₂ H w)) = Wr.valuation t' ^ m₀
    rw [hn, this]

end G
end PadicSections

end
