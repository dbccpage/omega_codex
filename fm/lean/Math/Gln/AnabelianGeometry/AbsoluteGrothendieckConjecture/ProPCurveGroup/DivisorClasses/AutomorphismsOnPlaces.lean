import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

section Gen
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem place_ext_of_mem_iff₂ {V W : Place k F} (h : ∀ z, z ∈ V.1 ↔ z ∈ W.1) : V = W :=
  Subtype.ext (SetLike.ext h)

theorem place_valuation_le_iff_div_mem (V : Place k F) (a : F) {b : F} (hb : b ≠ 0) :
    V.1.valuation a ≤ V.1.valuation b ↔ a / b ∈ V.1 := by
  rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))]

theorem valuation_ringEquiv_le_iff (e : F ≃+* F) {V W : Place k F} (h : ∀ z, e z ∈ W.1 ↔ z ∈ V.1) (a b : F) :
    W.1.valuation (e a) ≤ W.1.valuation (e b) ↔ V.1.valuation a ≤ V.1.valuation b := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, map_eq_zero]
  · rw [place_valuation_le_iff_div_mem W _ ((map_ne_zero e).mpr hb), place_valuation_le_iff_div_mem V _ hb, ← map_div₀, h]

theorem tr_lt1 (e : F ≃+* F) {V W : Place k F} (h : ∀ z, e z ∈ W.1 ↔ z ∈ V.1) (a : F) :
    W.1.valuation (e a) < 1 ↔ V.1.valuation a < 1 := by
  have := (valuation_ringEquiv_le_iff e h 1 a).not
  simp only [not_le, map_one] at this
  exact this

theorem isUnif_ringEquiv_apply (e : F ≃+* F) {V W : Place k F} (h : ∀ z, e z ∈ W.1 ↔ z ∈ V.1) {t : F}
    (ht : IsUnif V t) : IsUnif W (e t) := by
  refine ⟨(map_ne_zero e).mpr ht.1, (tr_lt1 e h t).mpr ht.2.1, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  exact (valuation_ringEquiv_le_iff e h a t).mpr (ht.2.2 a ((tr_lt1 e h a).mp ha))

theorem tr_ord (e : F ≃+* F) {V W : Place k F} (h : ∀ z, e z ∈ W.1 ↔ z ∈ V.1) (f : F) :
    ord W (e f) = ord V f := by
  by_cases hf : f = 0
  · subst hf
    rw [map_zero, ord_zero, ord_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have hs := ord_spec V ht hf
  apply ord_eq_of_val W (isUnif_ringEquiv_apply e h ht)
  rw [← map_zpow₀ W.1.valuation, ← map_zpow₀ e]
  rw [← map_zpow₀ V.1.valuation] at hs
  exact le_antisymm ((valuation_ringEquiv_le_iff e h _ _).mpr hs.le) ((valuation_ringEquiv_le_iff e h _ _).mpr hs.ge)

def mapPlaceOfConstMem (e : F ≃+* F) (V : Place k F) (h : ∀ c : k, e.symm (algebraMap k F c) ∈ V.1) : Place k F :=
    ⟨V.1.comap e.symm.toRingHom, fun c => h c, fun ht => V.2.2 (by
      refine top_unique fun z _ => ?_
      have h2 : e z ∈ V.1.comap e.symm.toRingHom := by rw [ht]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h2
      simpa using h2)⟩

open Classical in
def mapPlaceRingEquiv (e : F ≃+* F) (V : Place k F) : Place k F :=
  if h : ∀ c : k, e.symm (algebraMap k F c) ∈ V.1 then mapPlaceOfConstMem e V h else V

theorem mem_mapPlace_iff (e : F ≃+* F) (V : Place k F) (h : ∀ c : k, e.symm (algebraMap k F c) ∈ V.1) (z : F) :
    z ∈ (mapPlaceRingEquiv e V).1 ↔ e.symm z ∈ V.1 := by
  have h2 : mapPlaceRingEquiv e V = mapPlaceOfConstMem e V h := dif_pos h
  rw [h2]
  exact Iff.rfl

theorem apply_mem_mapPlace_iff (e : F ≃+* F) (V : Place k F) (h : ∀ c : k, e.symm (algebraMap k F c) ∈ V.1) (z : F) :
    e z ∈ (mapPlaceRingEquiv e V).1 ↔ z ∈ V.1 := by
  rw [mem_mapPlace_iff e V h, e.symm_apply_apply]

end Gen
end
end AbsoluteGrothendieck.CurveSurfaceGroup
