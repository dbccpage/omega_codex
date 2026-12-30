import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

namespace PadicSections
namespace G

open PadicSections.B

section one
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_of_isDivOf {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hg : IsDivOf k F g E) :
    IsDivOf k F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₄ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) : IsDivOf k F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_algebraMap_of_ne_zero {c : k} (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := by
  intro V t _
  rw [PadicSections.K.PlaceFunctionValue.cval V hc, Finsupp.zero_apply, zpow_zero]

theorem placeValue_algebraMap (V : HPlace k F) (c : k) : PlaceValue V (algebraMap k F c) = c :=
  placeValue_eq (PadicSections.K.PlaceFunctionValue.const V c)

theorem placeValue_one₃ (V : HPlace k F) : PlaceValue V (1 : F) = 1 := by
  have := placeValue_algebraMap V (1 : k); rwa [map_one] at this

variable [IsAlgClosed k]

theorem placeValue_mul₂ (hF : IsFunField k F) {V : HPlace k F} {a b : F} (ha : a ∈ V.1) (hb : b ∈ V.1) :
    PlaceValue V (a * b) = PlaceValue V a * PlaceValue V b :=
  placeValue_eq (PadicSections.K.PlaceFunctionValue.mul (fontaineMazurCompatibleSystem₂_value hF ha) (fontaineMazurCompatibleSystem₂_value hF hb))

theorem inv_mem_of_placeValue_ne_zero (hF : IsFunField k F) {V : HPlace k F} {a : F} (ha : a ∈ V.1)
    (h0 : PlaceValue V a ≠ 0) : a⁻¹ ∈ V.1 :=
  PadicSections.K.PlaceFunctionValue.mem (PadicSections.K.PlaceFunctionValue.inv (fontaineMazurCompatibleSystem₂_value hF ha) h0)

theorem placeValue_inv (hF : IsFunField k F) {V : HPlace k F} {a : F} (ha : a ∈ V.1)
    (h0 : PlaceValue V a ≠ 0) : PlaceValue V a⁻¹ = (PlaceValue V a)⁻¹ :=
  placeValue_eq (PadicSections.K.PlaceFunctionValue.inv (fontaineMazurCompatibleSystem₂_value hF ha) h0)

theorem placeValue_eq_zero_iff₂ (hF : IsFunField k F) {V : HPlace k F} {a : F} (ha : a ∈ V.1) :
    PlaceValue V a = 0 ↔ V.1.valuation a < 1 := by
  constructor
  · intro h
    have := fontaineMazurCompatibleSystem₂_value hF ha
    rwa [h, map_zero, sub_zero] at this
  · intro h
    exact placeValue_eq (by rwa [map_zero, sub_zero])

end one

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

theorem divisorPushforward_apply_equiv (be : HPlace k L ≃ HPlace k' L') (E : HDiv k L) (V : HPlace k L) :
    DivisorPushforward be E (be V) = E V := by
  unfold DivisorPushforward
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective be.injective E V

theorem eq_of_divisorPushforward_eq (be : HPlace k L ≃ HPlace k' L') {E E' : HDiv k L}
    (h : DivisorPushforward be E = DivisorPushforward be E') : E = E' :=
  Finsupp.ext fun V => by rw [← divisorPushforward_apply_equiv be E V, h, divisorPushforward_apply_equiv]

theorem push_symm (be : HPlace k L ≃ HPlace k' L') (D : HDiv k' L') :
    DivisorPushforward be (DivisorPushforward be.symm D) = D :=
  Finsupp.ext fun W => by
    have h1 := divisorPushforward_apply_equiv be (DivisorPushforward be.symm D) (be.symm W)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    have h2 := divisorPushforward_apply_equiv be.symm D W
    exact h2

def IsDivisorPartner (be : HPlace k L ≃ HPlace k' L') (h : L) (h' : L') : Prop :=
  ∃ E : HDiv k L, IsDivOf k L h E ∧ IsDivOf k' L' h' (DivisorPushforward be E)

variable {be : HPlace k L ≃ HPlace k' L'}

theorem IsDivisorPartner.mul {a b : L} {a' b' : L'} (ha : IsDivisorPartner be a a') (hb : IsDivisorPartner be b b') :
    IsDivisorPartner be (a * b) (a' * b') := by
  obtain ⟨E, h1, h2⟩ := ha
  obtain ⟨E', h3, h4⟩ := hb
  refine ⟨E + E', isDivOf_mul_of_isDivOf h1 h3, ?_⟩
  rw [map_add]; exact isDivOf_mul_of_isDivOf h2 h4

theorem IsDivisorPartner.inv {a : L} {a' : L'} (ha : IsDivisorPartner be a a') : IsDivisorPartner be a⁻¹ a'⁻¹ := by
  obtain ⟨E, h1, h2⟩ := ha
  refine ⟨-E, isDivOf_inv_neg₄ h1, ?_⟩
  rw [map_neg]; exact isDivOf_inv_neg₄ h2

theorem IsDivisorPartner.one : IsDivisorPartner be (1 : L) (1 : L') :=
  ⟨0, fun V t _ => by simp, by rw [map_zero]; exact fun V t _ => by simp⟩

theorem IsDivisorPartner.const_smul {a : L} {a' : L'} (ha : IsDivisorPartner be a a') {c : k} (hc : c ≠ 0) {c' : k'}
    (hc' : c' ≠ 0) : IsDivisorPartner be (algebraMap k L c * a) (algebraMap k' L' c' * a') := by
  obtain ⟨E, h1, h2⟩ := ha
  refine ⟨0 + E, isDivOf_mul_of_isDivOf (isDivOf_algebraMap_of_ne_zero hc) h1, ?_⟩
  rw [map_add, map_zero]; exact isDivOf_mul_of_isDivOf (isDivOf_algebraMap_of_ne_zero hc') h2

variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
include hF hF'

theorem IsDivisorPartner.ne_zero {a : L} {a' : L'} (ha : IsDivisorPartner be a a') : a ≠ 0 ∧ a' ≠ 0 := by
  obtain ⟨E, h1, h2⟩ := ha
  exact ⟨fontaineMazurCompatibleSystem₂_ne_zero hF h1, fontaineMazurCompatibleSystem₂_ne_zero hF' h2⟩

theorem IsDivisorPartner.mem_iff {a : L} {a' : L'} (ha : IsDivisorPartner be a a') (V : HPlace k L) :
    a ∈ V.1 ↔ a' ∈ (be V).1 := by
  obtain ⟨E, h1, h2⟩ := ha
  rw [fontaineMazurCompatibleSystem₂_mem_iff hF h1, fontaineMazurCompatibleSystem₂_mem_iff hF' h2, divisorPushforward_apply_equiv]

theorem IsDivisorPartner.lt_iff {a : L} {a' : L'} (ha : IsDivisorPartner be a a') (V : HPlace k L) :
    V.1.valuation a < 1 ↔ (be V).1.valuation a' < 1 := by
  obtain ⟨E, h1, h2⟩ := ha
  rw [fontaineMazurCompatibleSystem₂_lt_iff hF h1, fontaineMazurCompatibleSystem₂_lt_iff hF' h2, divisorPushforward_apply_equiv]

theorem IsDivisorPartner.ev_zero_iff {a : L} {a' : L'} (ha : IsDivisorPartner be a a') {V : HPlace k L}
    (hm : a ∈ V.1) : PlaceValue V a = 0 ↔ PlaceValue (be V) a' = 0 := by
  rw [placeValue_eq_zero_iff₂ hF hm, placeValue_eq_zero_iff₂ hF' ((ha.mem_iff hF hF' V).1 hm), ha.lt_iff hF hF']

omit hF' in
theorem exists_ne_zero_eq_const_mul_of_isDivOf {a b : L} {E : HDiv k L} (ha : IsDivOf k L a E) (hb : IsDivOf k L b E) :
    ∃ c : k, c ≠ 0 ∧ a = algebraMap k L c * b := by
  have hb0 := fontaineMazurCompatibleSystem₂_ne_zero hF hb
  have hq : IsDivOf k L (a * b⁻¹) 0 := by
    have := isDivOf_mul_of_isDivOf ha (isDivOf_inv_neg₄ hb)
    rwa [add_neg_cancel] at this
  obtain ⟨c, hc⟩ := fontaineMazurCompatibleSystem₂_const hF hq
  have ha0 := fontaineMazurCompatibleSystem₂_ne_zero hF ha
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hc
    exact mul_ne_zero ha0 (inv_ne_zero hb0) hc
  · rw [← hc]; field_simp

theorem IsDivisorPartner.exists (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L') {a : L}
    (ha : a ≠ 0) : ∃ a', IsDivisorPartner be a a' := by
  obtain ⟨E, hE⟩ := fontaineMazurCompatibleSystem₂_div hF ha
  obtain ⟨a', -, ha'⟩ := (hprin E).1 ⟨a, ha, hE⟩
  exact ⟨a', E, hE, ha'⟩

theorem IsDivisorPartner.uniq {a : L} {a' b' : L'} (ha : IsDivisorPartner be a a') (hb : IsDivisorPartner be a b') :
    ∃ c : k', c ≠ 0 ∧ a' = algebraMap k' L' c * b' := by
  obtain ⟨E, h1, h2⟩ := ha
  obtain ⟨E', h3, h4⟩ := hb
  rw [fontaineMazurCompatibleSystem₂_div_uniq hF h3 h1] at h4
  exact exists_ne_zero_eq_const_mul_of_isDivOf hF' h2 h4

theorem IsDivisorPartner.ev_eq (exists_place_above₆ : FibrePropertyAll be) {h : L} {h' : L'} (hp : IsDivisorPartner be h h')
    {V W : HPlace k L} (hV : h ∈ V.1) (hW : h ∈ W.1) (he : PlaceValue V h = PlaceValue W h) :
    PlaceValue (be V) h' = PlaceValue (be W) h' := by
  by_cases hc : h ∈ Set.range (algebraMap k L)
  · obtain ⟨c, rfl⟩ := hc
    obtain ⟨E, h1, h2⟩ := hp
    have hc0 : c ≠ 0 := by
      rintro rfl; exact fontaineMazurCompatibleSystem₂_ne_zero hF h1 (map_zero _)
    have h0 := fontaineMazurCompatibleSystem₂_div_uniq hF h1 (isDivOf_algebraMap_of_ne_zero hc0)
    rw [h0, map_zero] at h2
    obtain ⟨c', rfl⟩ := fontaineMazurCompatibleSystem₂_const hF' h2
    rw [placeValue_algebraMap, placeValue_algebraMap]
  · obtain ⟨E, h1, h2⟩ := hp
    obtain ⟨c', hc'⟩ := exists_place_above₆ h E hc h1 h' h2 (PlaceValue V h)
    have hne : h - algebraMap k L (PlaceValue V h) ≠ 0 := fun e => hc ⟨PlaceValue V h, (sub_eq_zero.1 e).symm⟩
    obtain ⟨G, hG⟩ := fontaineMazurCompatibleSystem₂_div hF hne
    have hG' := hc' G hG
    have key : ∀ U : HPlace k L, h ∈ U.1 → PlaceValue U h = PlaceValue V h → PlaceValue (be U) h' = c' := by
      intro U hU hUe
      have h3 : U.1.valuation (h - algebraMap k L (PlaceValue V h)) < 1 := by
        rw [← hUe]; exact fontaineMazurCompatibleSystem₂_value hF hU
      rw [fontaineMazurCompatibleSystem₂_lt_iff hF hG] at h3
      have h4 : (be U).1.valuation (h' - algebraMap k' L' c') < 1 := by
        rw [fontaineMazurCompatibleSystem₂_lt_iff hF' hG', divisorPushforward_apply_equiv]; exact h3
      exact placeValue_eq h4
    rw [key V hV rfl, key W hW he.symm]

end G
end PadicSections
