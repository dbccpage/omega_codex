import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField

theorem valuation_le_iff_mul_inv_mem {X : Type} [Field X] (V : ValuationSubring X) (a b : X) :
    V.valuation a ≤ V.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a * b⁻¹ ∈ V) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, map_eq_zero, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
  · have h0 : 0 < V.valuation b := by
      rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 hb
    simp only [hb, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    constructor
    · intro h
      calc V.valuation a * (V.valuation b)⁻¹ ≤ V.valuation b * (V.valuation b)⁻¹ := by
            gcongr
        _ = 1 := mul_inv_cancel₀ h0.ne'
    · intro h
      have : V.valuation a * (V.valuation b)⁻¹ * V.valuation b ≤ 1 * V.valuation b := by
        gcongr
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one] at this

theorem uniformizer_map_ringEquiv {X Y : Type} [Field X] [Field Y] (e : X ≃+* Y) (W : ValuationSubring Y)
    (t : X) (h : (W.comap e.toRingHom).valuation t < 1 ∧ ∀ a : X,
      (W.comap e.toRingHom).valuation a < 1 →
        (W.comap e.toRingHom).valuation a ≤ (W.comap e.toRingHom).valuation t) :
    W.valuation (e t) < 1 ∧ ∀ a : Y, W.valuation a < 1 → W.valuation a ≤ W.valuation (e t) := by
  have hlt : ∀ x : X, (W.comap e.toRingHom).valuation x < 1 ↔ W.valuation (e x) < 1 :=
    fun x => valuation_comap_lt_one_iff₉ e.toRingHom W x
  refine ⟨(hlt t).1 h.1, fun a ha => ?_⟩
  have ha' : (W.comap e.toRingHom).valuation (e.symm a) < 1 := by
    rw [hlt, RingEquiv.apply_symm_apply]; exact ha
  have h2 := h.2 _ ha'
  rw [valuation_le_iff_mul_inv_mem] at h2 ⊢
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact ⟨by rw [h3, map_zero], by rw [← RingEquiv.apply_symm_apply e a, h4, map_zero]⟩
  · right
    refine ⟨fun h5 => h3 (e.injective (by rw [h5, map_zero])), ?_⟩
    have : e (e.symm a * t⁻¹) = a * (e t)⁻¹ := by
      rw [map_mul, map_inv₀, RingEquiv.apply_symm_apply]
    rw [← this]
    exact h4

theorem isUnramifiedOffPlaces_fieldRange {k R L Eb A : Type} [Field k] [Field R] [Field L] [Field Eb] [Field A]
    [Algebra k L] [Algebra R L] [Algebra L Eb] [Algebra R Eb] [IsScalarTower R L Eb]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A]
    (hRk : ∀ r : R, ∃ c : k, algebraMap R L r = algebraMap k L c)
    (T : Set (HPlace R L)) (S : Set (HPlace k L)) (hTS : ∀ V ∈ T, ∃ V' ∈ S, V'.1 = V.1)
    (j : Eb →ₐ[L] A) (hu : IsUnramifiedOffPlaces T Eb) : IsUnramifiedOffPlaces S j.fieldRange := by
  intro W V hV hVW t ht
  let e : Eb ≃ₐ[L] j.fieldRange := AlgEquiv.ofInjectiveField j
  have hne : W.1.comap e.toRingEquiv.toRingHom ≠ ⊤ := by
    intro h
    apply W.2.2
    rw [eq_top_iff]
    intro y _
    have : e.symm y ∈ W.1.comap e.toRingEquiv.toRingHom := by rw [h]; trivial
    simpa using this
  let W' : HPlace R Eb := ⟨W.1.comap e.toRingEquiv.toRingHom, fun r => by
      obtain ⟨c, hc⟩ := hRk r
      show e (algebraMap R Eb r) ∈ W.1
      rw [IsScalarTower.algebraMap_apply R L Eb, hc, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply]
      exact W.2.1 c, hne⟩
  let V' : HPlace R L := ⟨V.1, fun r => by
      obtain ⟨c, hc⟩ := hRk r
      rw [hc]; exact V.2.1 c, V.2.2⟩
  have hV' : V' ∉ T := by
    intro h
    obtain ⟨V'', hV'', heq⟩ := hTS V' h
    have : V'' = V := Subtype.ext heq
    exact hV (this ▸ hV'')
  have hV'W : V'.1 = W'.1.comap (algebraMap L Eb) := by
    show V.1 = (W.1.comap e.toRingEquiv.toRingHom).comap (algebraMap L Eb)
    rw [hVW]
    ext a
    simp only [ValuationSubring.mem_comap]
    show algebraMap L j.fieldRange a ∈ W.1 ↔ e (algebraMap L Eb a) ∈ W.1
    rw [AlgEquiv.commutes]
  have h1 := hu W' V' hV' hV'W t ht
  have h2 := uniformizer_map_ringEquiv e.toRingEquiv W.1 (algebraMap L Eb t) h1
  have h3 : e.toRingEquiv (algebraMap L Eb t) = algebraMap L j.fieldRange t := e.commutes t
  rw [h3] at h2
  exact h2

end G
end PadicSections
