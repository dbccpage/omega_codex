import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevFixedPlaceCase
open PadicSections.B PadicSections.G.FunctionFieldChebotarev PadicSections.G.TwistedFrobeniusFixedPlaces

variable {ka E E₁ : Type} [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
  {σ : E₁ ≃ₐ[E] E₁}

theorem fixed_case (T : ConstantExtensionTwist ka E E₁ σ) {t : E} (ht : Transcendental ka t) {s : ℕ} (hs1 : 1 ≤ s)
    (hs : s % T.o = 1 % T.o) {V : HPlace T.k T.L} (hV : (K.PlacePermOfAut T.ps ^ s) V = V)
    (hbV : fE T t ∈ V.1)
    (hno : ¬ ∃ v ∈ ChebSet (ka := ka) σ, Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (T.a * s)) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (T.a * s) / 2 ∧ PlaceValue V (fE T t) ^ (Nat.card ka ^ d) = PlaceValue V (fE T t) := by
  have := T.ac
  set w : ValuationSubring E₁ := V.1.comap (algebraMap E₁ T.L) with hw
  set v : ValuationSubring E := w.comap (algebraMap E E₁) with hvw
  have hv : v = V.1.comap (fE T) := by ext x; rfl
  have hn1 : 1 ≤ T.a * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := T.a_pos; omega) (by omega))
  have hN : 1 < Nat.card ka ^ (T.a * s) := Nat.one_lt_pow (by omega) (by have := hq (ka := ka); omega)
  have F1 : ∀ a ∈ v, v.valuation (a ^ (Nat.card ka ^ (T.a * s)) - a) < 1 := by
    intro a ha
    have ha' : fE T a ∈ V.1 := by rw [hv] at ha; exact ha
    rw [valuation_comap_lt_one_iff₁₅ (fE T) V.1 v hv, map_sub, map_pow, Valuation.map_sub_swap]
    have := frob_gen T hV ha'
    rwa [iterate_fixes_base_field T s a] at this
  have hk := (ChebotarevResidueCount.res_iff v _).1 F1
  obtain ⟨hfin, d, hd1, hcard⟩ := ChebotarevResidueCount.card_res (ka := ka) v hN hk
  have hft := Fintype.ofFinite (IsLocalRing.ResidueField v)
  have hdd : d ∣ T.a * s := ChebotarevSmallDegreeRoots.dvd_of_pow hq (by rw [← Nat.card_eq_fintype_card, hcard]) hk
  have htv : t ∈ v := by rw [hv]; exact hbV
  have hdn : d ≠ T.a * s := by
    rintro rfl
    apply hno
    refine ⟨v, ⟨fun htop => ?_, w, rfl, fun a => ?_, fun a ha => ?_⟩, hcard⟩
    · have hx0 : t ^ (Nat.card ka ^ (T.a * s)) - t ≠ 0 := sub_ne_zero.2 (ChebotarevResidueCount.pow_ne_of_trans ht hN)
      have hx := F1 t htv
      have hi : (t ^ (Nat.card ka ^ (T.a * s)) - t)⁻¹ ∈ v := by rw [htop]; exact ValuationSubring.mem_top _
      have h2 : v.valuation (t ^ (Nat.card ka ^ (T.a * s)) - t) * v.valuation (t ^ (Nat.card ka ^ (T.a * s)) - t)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h3 := mul_lt_one_of_lt_of_le hx ((v.valuation_le_one_iff _).2 hi)
      rw [h2] at h3; exact lt_irrefl _ h3
    · change algebraMap E₁ T.L (σ a) ∈ V.1 ↔ algebraMap E₁ T.L a ∈ V.1
      rw [← T.res s hs a]; exact ChebotarevFixedPlaceResidue.fix_mem T.ps hV _
    · rw [hcard, valuation_comap_lt_one_iff₁₅ (algebraMap E₁ T.L) V.1 w rfl, map_sub, map_pow, ← T.res s hs a]
      exact frob_gen T hV ha
  refine ⟨d, hd1, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hdd
    have he0 : e ≠ 0 := by rintro rfl; omega
    have he1 : e ≠ 1 := by rintro rfl; exact hdn (by rw [he, mul_one])
    have : d * 2 ≤ d * e := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hkd : ∀ y : IsLocalRing.ResidueField v, y ^ (Nat.card ka ^ d) = y := by
      intro y; rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card y
    have F2 := (ChebotarevResidueCount.res_iff v _).2 hkd t htv
    rw [valuation_comap_lt_one_iff₁₅ (fE T) V.1 v hv, map_sub, map_pow] at F2
    have hc := fontaineMazurCompatibleSystem₂_value T.fun_field hbV
    have h2 := ChebotarevResidueCount.pow_sub_lt V.1 hbV (V.2.1 _) hc (Nat.card ka ^ d)
    rw [← map_pow (algebraMap T.k T.L)] at h2
    set b := fE T t
    set c := PlaceValue V b
    have e : algebraMap T.k T.L (c ^ Nat.card ka ^ d - c) =
        ((b ^ Nat.card ka ^ d - b) - (b ^ Nat.card ka ^ d - algebraMap T.k T.L (c ^ Nat.card ka ^ d))) +
          (b - algebraMap T.k T.L c) := by rw [map_sub]; ring
    have h3 : V.1.valuation (algebraMap T.k T.L (c ^ Nat.card ka ^ d - c)) < 1 := by
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt F2 h2)) hc)
    exact sub_eq_zero.1 (ChebotarevPoleDivisor.const_lt V _ h3)

end ChebotarevFixedPlaceCase
end G
end PadicSections
