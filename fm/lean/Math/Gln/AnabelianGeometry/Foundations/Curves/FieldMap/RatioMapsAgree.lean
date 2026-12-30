import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValueRatios

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

noncomputable def ValueRatioMap (be : HPlace k L ≃ HPlace k' L') (V W : HPlace k L) (a : k) : k' :=
  Classical.epsilon (ValueRatioRel be V W a)

variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
include hF hF'

theorem ValueRatioRel.zero {V W : HPlace k L} {b : k'} (h : ValueRatioRel be V W 0 b) : b = 0 := by
  obtain ⟨f, f', p, mV, mW, e, ev, ev'⟩ := h
  have e' : PlaceValue (be W) f' ≠ 0 := fun h => e ((p.ev_zero_iff hF hF' mW).2 h)
  have z1 : PlaceValue (be V) f' = 0 := (p.ev_zero_iff hF hF' mV).1 (by rw [ev, zero_mul])
  rw [z1] at ev'
  exact (mul_eq_zero.1 ev'.symm).resolve_right e'

theorem ValueRatioRel.total (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V W : HPlace k L} (hVW : V ≠ W) (a : k) : ∃ b, ValueRatioRel be V W a b := by
  classical
  obtain ⟨f, hf⟩ := fontaineMazurCompatibleSystem₂_interp hF {V, W} (fun U => if U = V then a else 1)
  have hV := hf V (by simp)
  have hW := hf W (by simp)
  simp only [eq_self_iff_true, if_true, if_neg hVW.symm] at hV hW
  have fV := PadicSections.K.PlaceFunctionValue.mem hV
  have fW := PadicSections.K.PlaceFunctionValue.mem hW
  have eV := placeValue_eq hV
  have eW := placeValue_eq hW
  have f0 : f ≠ 0 := by
    rintro rfl
    have : PlaceValue W (0 : L) = 0 := placeValue_eq (by simp)
    rw [eW] at this; exact one_ne_zero this
  obtain ⟨f', p⟩ := IsDivisorPartner.exists hF hF' hprin f0
  have e' : PlaceValue (be W) f' ≠ 0 := fun h => by
    have := (p.ev_zero_iff hF hF' fW).2 h
    rw [eW] at this; exact one_ne_zero this
  exact ⟨PlaceValue (be V) f' / PlaceValue (be W) f', f, f', p, fV, fW, by rw [eW]; exact one_ne_zero,
    by rw [eV, eW, mul_one], by rw [div_mul_cancel₀ _ e']⟩

theorem ValueRatioRel.three (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V Z W : HPlace k L} (h1 : V ≠ Z) (h2 : Z ≠ W) (h3 : V ≠ W) (a c : k) (hc : c ≠ 0) :
    ∃ x y, ValueRatioRel be V Z a x ∧ ValueRatioRel be Z W c y ∧ ValueRatioRel be V W (a * c) (x * y) := by
  classical
  obtain ⟨f, hf⟩ := fontaineMazurCompatibleSystem₂_interp hF {V, Z, W}
    (fun U => if U = V then a * c else if U = Z then c else 1)
  have hV := hf V (by simp)
  have hZ := hf Z (by simp)
  have hW := hf W (by simp)
  simp only [eq_self_iff_true, if_true, if_neg h1.symm, if_neg h3.symm, if_neg h2.symm] at hV hZ hW
  have fV := PadicSections.K.PlaceFunctionValue.mem hV
  have fZ := PadicSections.K.PlaceFunctionValue.mem hZ
  have fW := PadicSections.K.PlaceFunctionValue.mem hW
  have eV := placeValue_eq hV
  have eZ := placeValue_eq hZ
  have eW := placeValue_eq hW
  have f0 : f ≠ 0 := by
    rintro rfl
    have : PlaceValue W (0 : L) = 0 := placeValue_eq (by simp)
    rw [eW] at this; exact one_ne_zero this
  obtain ⟨f', p⟩ := IsDivisorPartner.exists hF hF' hprin f0
  have eZ' : PlaceValue (be Z) f' ≠ 0 := fun h => by
    have := (p.ev_zero_iff hF hF' fZ).2 h
    rw [eZ] at this; exact hc this
  have eW' : PlaceValue (be W) f' ≠ 0 := fun h => by
    have := (p.ev_zero_iff hF hF' fW).2 h
    rw [eW] at this; exact one_ne_zero this
  refine ⟨PlaceValue (be V) f' / PlaceValue (be Z) f', PlaceValue (be Z) f' / PlaceValue (be W) f',
    ⟨f, f', p, fV, fZ, by rw [eZ]; exact hc, by rw [eV, eZ], by rw [div_mul_cancel₀ _ eZ']⟩,
    ⟨f, f', p, fZ, fW, by rw [eW]; exact one_ne_zero, by rw [eZ, eW, mul_one],
      by rw [div_mul_cancel₀ _ eW']⟩,
    ⟨f, f', p, fV, fW, by rw [eW]; exact one_ne_zero, by rw [eV, eW, mul_one], ?_⟩⟩
  field_simp


theorem valueRatioMap_spec (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V W : HPlace k L} (hVW : V ≠ W) (a : k) : ValueRatioRel be V W a (ValueRatioMap be V W a) :=
  Classical.epsilon_spec (ValueRatioRel.total hF hF' hprin hVW a)

theorem valueRatioMap_eq (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V W : HPlace k L} (hVW : V ≠ W) {a : k} {b : k'} (h : ValueRatioRel be V W a b) : b = ValueRatioMap be V W a :=
  ValueRatioRel.func hF hF' exists_place_above₆ h (valueRatioMap_spec hF hF' hprin hVW a)

theorem valueRatioMap_left (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V Z W : HPlace k L} (h1 : V ≠ Z) (h2 : Z ≠ W) (h3 : V ≠ W) (a : k) :
    ValueRatioMap be V W a = ValueRatioMap be V Z a := by
  obtain ⟨x, y, r1, r2, r3⟩ := ValueRatioRel.three hF hF' hprin h1 h2 h3 a 1 one_ne_zero
  have hy : y = 1 := ValueRatioRel.func hF hF' exists_place_above₆ r2 (ValueRatioRel.one hF hF' Z W)
  rw [hy, mul_one, mul_one] at r3
  rw [← valueRatioMap_eq hF hF' exists_place_above₆ hprin h3 r3, ← valueRatioMap_eq hF hF' exists_place_above₆ hprin h1 r1]

theorem valueRatioMap_zero₂ (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V W : HPlace k L} (hVW : V ≠ W) : ValueRatioMap be V W 0 = 0 :=
  ValueRatioRel.zero hF hF' (valueRatioMap_spec hF hF' hprin hVW 0)

theorem valueRatioMap_right (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {V Z W : HPlace k L} (h1 : V ≠ Z) (h2 : Z ≠ W) (h3 : V ≠ W) (c : k) :
    ValueRatioMap be V W c = ValueRatioMap be Z W c := by
  by_cases hc : c = 0
  · subst hc; rw [valueRatioMap_zero₂ hF hF' exists_place_above₆ hprin h3, valueRatioMap_zero₂ hF hF' exists_place_above₆ hprin h2]
  obtain ⟨x, y, r1, r2, r3⟩ := ValueRatioRel.three hF hF' hprin h1 h2 h3 1 c hc
  have hx : x = 1 := ValueRatioRel.func hF hF' exists_place_above₆ r1 (ValueRatioRel.one hF hF' V Z)
  rw [hx, one_mul, one_mul] at r3
  rw [← valueRatioMap_eq hF hF' exists_place_above₆ hprin h3 r3, ← valueRatioMap_eq hF hF' exists_place_above₆ hprin h2 r2]

theorem valueRatioMap_all (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {P Q : HPlace k L} (hPQ : P ≠ Q) {V W : HPlace k L} (hVW : V ≠ W) (a : k) :
    ValueRatioMap be V W a = ValueRatioMap be P Q a := by
  classical
  obtain ⟨Z, hZ⟩ := fontaineMazurCompatibleSystem₂_avoid hF {V, W, P, Q}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZ
  obtain ⟨hZV, hZW, hZP, hZQ⟩ := hZ
  have s1 := valueRatioMap_left hF hF' exists_place_above₆ hprin (Ne.symm hZV) hZW hVW a
  have s3 := valueRatioMap_left hF hF' exists_place_above₆ hprin (Ne.symm hZP) hZQ hPQ a
  by_cases hVP : V = P
  · subst hVP; rw [s1, s3]
  have s2 := valueRatioMap_right hF hF' exists_place_above₆ hprin hVP (Ne.symm hZP) (Ne.symm hZV) a
  rw [s1, s2, s3]

theorem valueRatioMap_rel (exists_place_above₆ : FibrePropertyAll be) (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {P Q : HPlace k L} (hPQ : P ≠ Q) {V W : HPlace k L} (hVW : V ≠ W) {a : k} {b : k'}
    (h : ValueRatioRel be V W a b) : b = ValueRatioMap be P Q a := by
  rw [valueRatioMap_eq hF hF' exists_place_above₆ hprin hVW h, valueRatioMap_all hF hF' exists_place_above₆ hprin hPQ hVW]

end G
end PadicSections
