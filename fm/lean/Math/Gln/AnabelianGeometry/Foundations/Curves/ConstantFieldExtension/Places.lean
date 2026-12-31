import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Statements
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

open Classical

namespace PadicSections.G.ValuationComapComparison₂

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem le_iff_div {F : Type} [Field F] (V : ValuationSubring F) (x y : F) (hy : y ≠ 0) :
    V.valuation x ≤ V.valuation y ↔ x / y ∈ V := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  have : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  exact (div_le_one₀ (zero_lt_iff.2 this)).symm

theorem val_le_comap {F E : Type} [Field F] [Field E] (f : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (h : V = W.comap f) (x y : F) (hy : y ≠ 0) :
    V.valuation x ≤ V.valuation y ↔ W.valuation (f x) ≤ W.valuation (f y) := by
  rw [le_iff_div _ _ _ hy, le_iff_div _ _ _ ((map_ne_zero f).2 hy), h, ValuationSubring.mem_comap,
    map_div₀]

theorem val_eq_comap {F E : Type} [Field F] [Field E] (f : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (h : V = W.comap f) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    V.valuation x = V.valuation y ↔ W.valuation (f x) = W.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, val_le_comap f V W h x y hy, val_le_comap f V W h y x hx]

theorem zpow_comap {F E : Type} [Field F] [Field E] (f : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (h : V = W.comap f) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (m n : ℤ)
    (hv : V.valuation x ^ m = V.valuation y ^ n) : W.valuation (f x) ^ m = W.valuation (f y) ^ n := by
  rw [← map_zpow₀ V.valuation, ← map_zpow₀ V.valuation] at hv
  rw [← map_zpow₀ W.valuation, ← map_zpow₀ W.valuation, ← map_zpow₀ f, ← map_zpow₀ f]
  exact (val_eq_comap f V W h _ _ (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)).1 hv

theorem unif_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {t t' : F}
    (ht : IsUnif V t) (ht' : IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem unif_ne {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) {t : F}
    (ht : IsUnif V t) : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])

section L

variable {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω] {L0 : IntermediateField K0 Ω}
  {k : Type} [Field k] [Algebra k Ω]

theorem injective_of_lk {C : Cv K0 Ω} {g : ℕ} {Fk : Type} [Field Fk] [Algebra k Fk] {j : Fk →+* C.F}
    {e : HPlace k Fk → C.CurvePlace₂} (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C L0 g j e) : Function.Injective e := by
  intro v v' h
  have h1 := (hL.2.2.2.1 v (e v)).1 rfl
  have h2 := (hL.2.2.2.1 v' (e v')).1 rfl
  rw [h] at h1
  exact Subtype.ext (h1.symm.trans h2)

theorem exists_eq_of_lk_of_comap_ne_top {C : Cv K0 Ω} {g : ℕ} {Fk : Type} [Field Fk] [Algebra k Fk] {j : Fk →+* C.F}
    {e : HPlace k Fk → C.CurvePlace₂} (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C L0 g j e) (W : C.CurvePlace₂) (h : W.1.comap j ≠ ⊤) :
    ∃ w : HPlace k Fk, W = e w ∧ w.1 = W.1.comap j := by
  refine ⟨⟨W.1.comap j, fun c => ?_, h⟩, (hL.2.2.2.1 _ W).2 rfl, rfl⟩
  rw [ValuationSubring.mem_comap, hL.1 c]
  exact W.2.1 _

theorem not_mem_range_of_lk_of_comap_eq_top {C : Cv K0 Ω} {g : ℕ} {Fk : Type} [Field Fk] [Algebra k Fk] {j : Fk →+* C.F}
    {e : HPlace k Fk → C.CurvePlace₂} (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve C L0 g j e) (W : C.CurvePlace₂) (h : W.1.comap j = ⊤) :
    W ∉ Set.range e := by
  rintro ⟨w, rfl⟩
  exact w.2.2 (((hL.2.2.2.1 w (e w)).1 rfl).symm.trans h)

end L

end PadicSections.G.ValuationComapComparison₂
