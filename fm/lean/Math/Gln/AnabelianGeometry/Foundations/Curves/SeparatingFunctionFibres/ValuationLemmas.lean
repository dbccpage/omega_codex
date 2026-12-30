import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.ExponentStatement
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.SinglePoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_algebraMap_const_eq_one₇ (P : HPlace k L) {e : k} (he : e ≠ 0) :
    P.1.valuation (algebraMap k L e) = 1 := by
  have h1 : P.1.valuation (algebraMap k L e) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 e)
  have h2 : P.1.valuation (algebraMap k L e⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 e⁻¹)
  have h3 : P.1.valuation (algebraMap k L e) * P.1.valuation (algebraMap k L e⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ he, map_one, map_one]
  by_contra hne
  have hlt : P.1.valuation (algebraMap k L e) < 1 := lt_of_le_of_ne h1 hne
  have : P.1.valuation (algebraMap k L e) * P.1.valuation (algebraMap k L e⁻¹) < 1 :=
    calc _ ≤ P.1.valuation (algebraMap k L e) * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _
      _ < 1 := hlt
  rw [h3] at this; exact lt_irrefl _ this

theorem one_lt_valuation_of_hasPoleOrderAt {c : HPlace k L} {f : L} {d : ℕ} (hf : HasPoleOrderAt c f d) (hd : 1 ≤ d) {u : L}
    (hu : IsUnif c u) : 1 < c.1.valuation f := by
  rw [hf u hu]
  have h0 : 0 < c.1.valuation u := zero_lt_iff.2 (Voc_unif_ne_zero c hu)
  have := (zpow_lt_zpow_iff_right_of_lt_one₀ h0 hu.1 (m := 0) (n := -(d : ℤ))).2 (by omega)
  simpa using this

theorem hasPoleOrderAt_sub_const {c : HPlace k L} {f : L} {d : ℕ} (hf : HasPoleOrderAt c f d) (hd : 1 ≤ d) (w : k) :
    HasPoleOrderAt c (f - algebraMap k L w) d := by
  intro u hu
  have hb := one_lt_valuation_of_hasPoleOrderAt hf hd hu
  have hw : c.1.valuation (-(algebraMap k L w)) < c.1.valuation f := by
    rw [Valuation.map_neg]
    exact lt_of_le_of_lt ((c.1.valuation_le_one_iff _).2 (c.2.1 w)) hb
  rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hw, hf u hu]

theorem lin_ac {c : HPlace k L} {f : L} {d : ℕ} (hf : HasPoleOnlyAt c f d) (w : k) :
    f - algebraMap k L w ∈ regularOffPlace c :=
  fun P hP => P.1.sub_mem (hf.2.1 P hP) (P.2.1 w)

theorem sub_algebraMap_ne_zero_of_transcendental₂ {f : L} (hf : Transcendental k f) (w : k) : f - algebraMap k L w ≠ 0 := by
  intro h; apply hf; rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap w

theorem valuation_sub_const_eq_one_of_ne_value (P : HPlace k L) {f : L} {x w : k} (hP : FunctionHasValueAtPlace P f x) (hw : w ≠ x) :
    P.1.valuation (f - algebraMap k L w) = 1 := by
  have e : f - algebraMap k L w = (f - algebraMap k L x) + algebraMap k L (x - w) := by
    rw [map_sub]; ring
  have h1 := valuation_algebraMap_const_eq_one₇ P (sub_ne_zero.2 (Ne.symm hw))
  rw [e, Valuation.map_add_eq_of_lt_right, h1]
  rw [h1]; exact hP

theorem place_ne_pole_of_hasValue {c P : HPlace k L} {f : L} {d : ℕ} (hf : HasPoleOrderAt c f d) (hd : 1 ≤ d)
    (hu : ∃ u, IsUnif c u) {x : k} (hP : FunctionHasValueAtPlace P f x) : P ≠ c := by
  rintro rfl
  obtain ⟨u, hu⟩ := hu
  have := hasPoleOrderAt_sub_const hf hd x u hu
  have hb := one_lt_valuation_of_hasPoleOrderAt hf hd hu
  have h2 : P.1.valuation (f - algebraMap k L x) = P.1.valuation f := by rw [this, hf u hu]
  have h3 : (FunctionHasValueAtPlace P f x) = (P.1.valuation (f - algebraMap k L x) < 1) := rfl
  rw [h3, h2] at hP
  exact absurd (lt_trans hP hb) (lt_irrefl _)

theorem mul_mem_regularOffPlace {c : HPlace k L} {a b : L} (ha : a ∈ regularOffPlace c) (hb : b ∈ regularOffPlace c) :
    a * b ∈ regularOffPlace c := fun P hP => P.1.mul_mem _ _ (ha P hP) (hb P hP)

theorem one_mem_regularOffPlace {c : HPlace k L} : (1 : L) ∈ regularOffPlace c := fun P _ => P.1.one_mem

theorem pow_mem_regularOffPlace {c : HPlace k L} {a : L} (ha : a ∈ regularOffPlace c) (e : ℕ) : a ^ e ∈ regularOffPlace c :=
  fun P hP => P.1.pow_mem (ha P hP) e

theorem hasPoleOrderAt_pow {c : HPlace k L} {x : L} {h : ℤ} (hx : HasPoleOrderAt c x h) (e : ℕ) :
    HasPoleOrderAt c (x ^ e) (e * h) := by
  intro u hu
  rw [map_pow, hx u hu, ← zpow_natCast, ← zpow_mul]; congr 1; ring

theorem hasPoleOrderAt_one {c : HPlace k L} : HasPoleOrderAt c (1 : L) 0 := by
  intro u hu; simp

theorem valuation_mul_pow_lt_one {c P : HPlace k L} {K w : L} (hK : K ∈ regularOffPlace c) (hP : P ≠ c)
    (hw : P.1.valuation w < 1) {e : ℕ} (he : 1 ≤ e) : P.1.valuation (K * w ^ e) < 1 := by
  have h1 : P.1.valuation K ≤ 1 := (P.1.valuation_le_one_iff _).2 (hK P hP)
  have h2 : P.1.valuation w ^ e < 1 := pow_lt_one₀ zero_le hw (by omega)
  rw [map_mul, map_pow]
  calc _ ≤ 1 * P.1.valuation w ^ e := mul_le_mul' h1 le_rfl
    _ = _ := one_mul _
    _ < 1 := h2

end

end G
end PadicSections
