import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.RatioMapsAgree

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']
variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
include hF hF'

theorem IsDivisorPartner.ev_eq_rev (exists_place_above₆ : FibrePropertyAll be) {h : L} {h' : L'} (hp : IsDivisorPartner be h h')
    {V W : HPlace k L} (hV : h ∈ V.1) (hW : h ∈ W.1)
    (he : PlaceValue (be V) h' = PlaceValue (be W) h') : PlaceValue V h = PlaceValue W h := by
  by_cases hc : h ∈ Set.range (algebraMap k L)
  · obtain ⟨c, rfl⟩ := hc
    rw [placeValue_algebraMap, placeValue_algebraMap]
  obtain ⟨E, h1, h2⟩ := hp
  have key : ∀ U : HPlace k L, h ∈ U.1 → ∃ G : HDiv k L, IsDivOf k L (h - algebraMap k L (PlaceValue U h)) G ∧
      IsDivOf k' L' (h' - algebraMap k' L' (PlaceValue (be U) h')) (DivisorPushforward be G) := by
    intro U hU
    obtain ⟨c', hc'⟩ := exists_place_above₆ h E hc h1 h' h2 (PlaceValue U h)
    have hne : h - algebraMap k L (PlaceValue U h) ≠ 0 := fun e => hc ⟨PlaceValue U h, (sub_eq_zero.1 e).symm⟩
    obtain ⟨G, hG⟩ := fontaineMazurCompatibleSystem₂_div hF hne
    have hG' := hc' G hG
    have h3 : U.1.valuation (h - algebraMap k L (PlaceValue U h)) < 1 := fontaineMazurCompatibleSystem₂_value hF hU
    rw [fontaineMazurCompatibleSystem₂_lt_iff hF hG] at h3
    have h4 : (be U).1.valuation (h' - algebraMap k' L' c') < 1 := by
      rw [fontaineMazurCompatibleSystem₂_lt_iff hF' hG', divisorPushforward_apply_equiv]; exact h3
    rw [placeValue_eq h4]
    exact ⟨G, hG, hG'⟩
  obtain ⟨G1, g1, g1'⟩ := key V hV
  obtain ⟨G2, g2, g2'⟩ := key W hW
  rw [he] at g1'
  have hG := eq_of_divisorPushforward_eq be (fontaineMazurCompatibleSystem₂_div_uniq hF' g1' g2')
  rw [hG] at g1
  obtain ⟨μ, -, hμ⟩ := exists_ne_zero_eq_const_mul_of_isDivOf hF g1 g2
  have hv2 : W.1.valuation (h - algebraMap k L (PlaceValue W h)) < 1 := fontaineMazurCompatibleSystem₂_value hF hW
  have hv1 : W.1.valuation (h - algebraMap k L (PlaceValue V h)) < 1 := by
    rw [hμ, map_mul]
    by_cases hμ0 : μ = 0
    · rw [hμ0, map_zero, map_zero, zero_mul]; exact zero_lt_one
    rw [PadicSections.K.PlaceFunctionValue.cval W hμ0, one_mul]; exact hv2
  exact PadicSections.K.PlaceFunctionValue.uniq hv1 hv2

variable (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
  {P Q : HPlace k L} (hPQ : P ≠ Q)
include exists_place_above₆ hprin hPQ

theorem valueRatioMap_mul (a c : k) : ValueRatioMap be P Q (a * c) = ValueRatioMap be P Q a * ValueRatioMap be P Q c :=
  (valueRatioMap_eq hF hF' exists_place_above₆ hprin hPQ ((valueRatioMap_spec hF hF' hprin hPQ a).mul hF hF'
    (valueRatioMap_spec hF hF' hprin hPQ c))).symm

theorem valueRatioMap_one : ValueRatioMap be P Q 1 = 1 :=
  (valueRatioMap_eq hF hF' exists_place_above₆ hprin hPQ (ValueRatioRel.one hF hF' P Q)).symm

theorem valueRatioMap_zero : ValueRatioMap be P Q 0 = 0 := valueRatioMap_zero₂ hF hF' exists_place_above₆ hprin hPQ

theorem valueRatioMap_ne_zero {a : k} (ha : a ≠ 0) : ValueRatioMap be P Q a ≠ 0 := by
  intro h
  have := valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ a a⁻¹
  rw [mul_inv_cancel₀ ha, valueRatioMap_one hF hF' exists_place_above₆ hprin hPQ, h, zero_mul] at this
  exact one_ne_zero this

theorem eq_one_of_valueRatioMap_eq_one {a : k} (ha : ValueRatioMap be P Q a = 1) : a = 1 := by
  have r := valueRatioMap_spec hF hF' hprin hPQ a
  rw [ha] at r
  obtain ⟨f, f', p, mP, mQ, e, ev, ev'⟩ := r
  rw [one_mul] at ev'
  have := p.ev_eq_rev hF hF' exists_place_above₆ mP mQ ev'
  rw [ev] at this
  exact mul_right_cancel₀ e (by rw [this, one_mul])

theorem valueRatioMap_injective : Function.Injective (ValueRatioMap be P Q) := by
  intro a c h
  by_cases hc : c = 0
  · subst hc
    by_contra ha
    exact valueRatioMap_ne_zero hF hF' exists_place_above₆ hprin hPQ ha (h.trans (valueRatioMap_zero hF hF' exists_place_above₆ hprin hPQ))
  have h1 : ValueRatioMap be P Q (a * c⁻¹) = 1 := by
    rw [valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ, h, ← valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ, mul_inv_cancel₀ hc,
      valueRatioMap_one hF hF' exists_place_above₆ hprin hPQ]
  have h2 := eq_one_of_valueRatioMap_eq_one hF hF' exists_place_above₆ hprin hPQ h1
  field_simp at h2
  exact h2


theorem valueRatioMap_surjective : Function.Surjective (ValueRatioMap be P Q) := by
  intro b
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, valueRatioMap_zero hF hF' exists_place_above₆ hprin hPQ]⟩
  classical
  obtain ⟨f, hf⟩ := fontaineMazurCompatibleSystem₂_interp hF {P, Q} (fun U => if U = P then 0 else 1)
  have hP := hf P (by simp)
  have hQ := hf Q (by simp)
  simp only [if_true, if_neg hPQ.symm] at hP hQ
  have fP := PadicSections.K.PlaceFunctionValue.mem hP
  have fQ := PadicSections.K.PlaceFunctionValue.mem hQ
  have eP := placeValue_eq hP
  have eQ := placeValue_eq hQ
  have f0 : f ≠ 0 := by
    rintro rfl
    have : PlaceValue Q (0 : L) = 0 := placeValue_eq (by simp)
    rw [eQ] at this; exact one_ne_zero this
  obtain ⟨f', p⟩ := IsDivisorPartner.exists hF hF' hprin f0
  obtain ⟨e'', he''⟩ : ∃ e'', PlaceValue (be Q) f' = e'' := ⟨_, rfl⟩
  have e' : e'' ≠ 0 := fun h => by
    rw [← he''] at h
    have := (p.ev_zero_iff hF hF' fQ).2 h
    rw [eQ] at this; exact one_ne_zero this
  have zP' : PlaceValue (be P) f' = 0 := (p.ev_zero_iff hF hF' fP).1 eP
  have hnc : f' - algebraMap k' L' (b * e'') ∉ Set.range (algebraMap k' L') := by
    rintro ⟨d, hd⟩
    have hf' : f' = algebraMap k' L' (d + b * e'') := by rw [map_add, hd]; ring
    have z1 := zP'
    rw [hf', placeValue_algebraMap] at z1
    have z2 := he''
    rw [hf', placeValue_algebraMap] at z2
    exact e' (by rw [← z2, z1])
  obtain ⟨W', hW'⟩ := fontaineMazurCompatibleSystem₂_zero hF' hnc
  have hVW : be (be.symm W') = W' := Equiv.apply_symm_apply be W'
  have mW' : f' ∈ W'.1 := by
    have h1 : f' - algebraMap k' L' (b * e'') ∈ W'.1 := (W'.1.valuation_le_one_iff _).1 hW'.le
    have h2 := W'.1.add_mem _ _ h1 (W'.2.1 (b * e''))
    rwa [sub_add_cancel] at h2
  have fV : f ∈ (be.symm W').1 := (p.mem_iff hF hF' _).2 (by rw [hVW]; exact mW')
  have evV' : PlaceValue (be (be.symm W')) f' = b * e'' := placeValue_eq (by rw [hVW]; exact hW')
  have r : ValueRatioRel be (be.symm W') Q (PlaceValue (be.symm W') f) b :=
    ⟨f, f', p, fV, fQ, by rw [eQ]; exact one_ne_zero, by rw [eQ, mul_one], by rw [evV', he'']⟩
  by_cases hVQ : be.symm W' = Q
  · have h1 : b * e'' = 1 * e'' := by rw [← evV', hVQ, he'', one_mul]
    have hb1 : b = 1 := mul_right_cancel₀ e' h1
    exact ⟨1, by rw [hb1, valueRatioMap_one hF hF' exists_place_above₆ hprin hPQ]⟩
  · exact ⟨PlaceValue (be.symm W') f, (valueRatioMap_rel hF hF' exists_place_above₆ hprin hPQ hVQ r).symm⟩

end G
end PadicSections
