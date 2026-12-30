import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ConstantsBijection

namespace PadicSections
namespace G

open PadicSections.B

section one
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]

theorem exists_place_placeValue_ne_zero_pair (hF : IsFunField k F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ X : HPlace k F, a ∈ X.1 ∧ b ∈ X.1 ∧ PlaceValue X a ≠ 0 ∧ PlaceValue X b ≠ 0 := by
  classical
  obtain ⟨Da, hDa⟩ := fontaineMazurCompatibleSystem₂_div hF ha
  obtain ⟨Db, hDb⟩ := fontaineMazurCompatibleSystem₂_div hF hb
  obtain ⟨X, hX⟩ := fontaineMazurCompatibleSystem₂_avoid hF (Da.support ∪ Db.support)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hX
  have ma : a ∈ X.1 := (fontaineMazurCompatibleSystem₂_mem_iff hF hDa X).2 (by rw [hX.1])
  have mb : b ∈ X.1 := (fontaineMazurCompatibleSystem₂_mem_iff hF hDb X).2 (by rw [hX.2])
  refine ⟨X, ma, mb, fun h => ?_, fun h => ?_⟩
  · rw [placeValue_eq_zero_iff₂ hF ma, fontaineMazurCompatibleSystem₂_lt_iff hF hDa, hX.1] at h; omega
  · rw [placeValue_eq_zero_iff₂ hF mb, fontaineMazurCompatibleSystem₂_lt_iff hF hDb, hX.2] at h; omega

theorem placeValue_const_mul (hF : IsFunField k F) {X : HPlace k F} {g : F} (hg : g ∈ X.1) (c : k) :
    PlaceValue X (algebraMap k F c * g) = c * PlaceValue X g := by
  rw [placeValue_mul₂ hF (X.2.1 c) hg, placeValue_algebraMap]

end one

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

def IsNormalizedPartner (be : HPlace k L ≃ HPlace k' L') (s : k → k') (h : L) (g : L') : Prop :=
  IsDivisorPartner be h g ∧ ∀ V : HPlace k L, h ∈ V.1 →
    (be V).1.valuation (g - algebraMap k' L' (s (PlaceValue V h))) < 1

variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
  (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
  {P Q : HPlace k L} (hPQ : P ≠ Q)
include hF hF' exists_place_above₆ hprin hPQ

theorem IsNormalizedPartner.eq_of {h : L} {g₁ g₂ : L'} (p : IsDivisorPartner be h g₁) (t : IsNormalizedPartner be (ValueRatioMap be P Q) h g₂)
    {X : HPlace k L} (hX : h ∈ X.1) (e : PlaceValue X h ≠ 0)
    (h1 : PlaceValue (be X) g₁ = ValueRatioMap be P Q (PlaceValue X h)) : g₁ = g₂ := by
  obtain ⟨μ, -, hμ⟩ := p.uniq hF hF' t.1
  have m2 : g₂ ∈ (be X).1 := (t.1.mem_iff hF hF' X).1 hX
  have h2 : PlaceValue (be X) g₂ = ValueRatioMap be P Q (PlaceValue X h) := placeValue_eq (t.2 X hX)
  rw [hμ, placeValue_const_mul hF' m2, h2] at h1
  have hs := valueRatioMap_ne_zero hF hF' exists_place_above₆ hprin hPQ e
  have : μ = 1 := mul_right_cancel₀ hs (by rw [h1, one_mul])
  rw [hμ, this, map_one, one_mul]

theorem IsNormalizedPartner.exists {h : L} (h0 : h ≠ 0) : ∃ g, IsNormalizedPartner be (ValueRatioMap be P Q) h g := by
  obtain ⟨X, hX, -, e, -⟩ := exists_place_placeValue_ne_zero_pair hF h0 h0
  obtain ⟨h', p⟩ := IsDivisorPartner.exists hF hF' hprin h0
  have mX' := (p.mem_iff hF hF' X).1 hX
  have e' : PlaceValue (be X) h' ≠ 0 := fun z => e ((p.ev_zero_iff hF hF' hX).2 z)
  set lam := ValueRatioMap be P Q (PlaceValue X h) / PlaceValue (be X) h' with hlam
  have hlam0 : lam ≠ 0 := div_ne_zero (valueRatioMap_ne_zero hF hF' exists_place_above₆ hprin hPQ e) e'
  have p2 : IsDivisorPartner be h (algebraMap k' L' lam * h') := by
    have := p.const_smul (one_ne_zero (α := k)) hlam0
    rwa [map_one, one_mul] at this
  refine ⟨_, p2, fun V hV => ?_⟩
  have mV' := (p.mem_iff hF hF' V).1 hV
  have hval := PadicSections.K.PlaceFunctionValue.mul (PadicSections.K.PlaceFunctionValue.const (be V) lam) (fontaineMazurCompatibleSystem₂_value hF' mV')
  suffices hs : lam * PlaceValue (be V) h' = ValueRatioMap be P Q (PlaceValue V h) by rw [← hs]; exact hval
  by_cases hz : PlaceValue V h = 0
  · rw [hz, (p.ev_zero_iff hF hF' hV).1 hz, mul_zero, valueRatioMap_zero hF hF' exists_place_above₆ hprin hPQ]
  by_cases hVX : V = X
  · subst hVX; rw [hlam, div_mul_cancel₀ _ e']
  have r : ValueRatioRel be V X (PlaceValue V h / PlaceValue X h) (PlaceValue (be V) h' / PlaceValue (be X) h') :=
    ⟨h, h', p, hV, hX, e, by rw [div_mul_cancel₀ _ e], by rw [div_mul_cancel₀ _ e']⟩
  have hr := valueRatioMap_rel hF hF' exists_place_above₆ hprin hPQ hVX r
  have hm := valueRatioMap_mul hF hF' exists_place_above₆ hprin hPQ (PlaceValue X h) (PlaceValue V h / PlaceValue X h)
  rw [mul_div_cancel₀ _ e] at hm
  rw [hm, ← hr, hlam]
  field_simp

end G
end PadicSections
