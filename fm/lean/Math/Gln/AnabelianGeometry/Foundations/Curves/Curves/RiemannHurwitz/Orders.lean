import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
noncomputable def PlaceOrder₂ (V : HPlace k F) (x : F) : ℤ :=
  if h : ∃ D : HDiv k F, IsDivOf k F x D then h.choose V else 0

theorem isUnif_valuation_pos₃ {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem ne_zero_of_isUnif₁₄ {V : HPlace k F} {t : F} (ht : IsUnif V t) : t ≠ 0 := fun h =>
  Voc_unif_ne_zero V ht (by rw [h, map_zero])

theorem placeOrder_eq_of_isDivOf (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {x : F} {D : HDiv k F}
    (hD : IsDivOf k F x D) (V : HPlace k F) : PlaceOrder₂ V x = D V := by
  have h : ∃ D : HDiv k F, IsDivOf k F x D := ⟨D, hD⟩
  unfold PlaceOrder₂
  rw [dif_pos h]
  obtain ⟨t, ht⟩ := hU V
  have e := (h.choose_spec V t ht).symm.trans (hD V t ht)
  exact zpow_right_injective₀ (isUnif_valuation_pos₃ ht) (ne_of_lt ht.1) e

variable (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
  (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
include hU hD

theorem valuation_eq_zpow_placeOrder₂ {x : F} (hx : x ≠ 0) (V : HPlace k F) {t : F} (ht : IsUnif V t) :
    V.1.valuation x = V.1.valuation t ^ PlaceOrder₂ V x := by
  obtain ⟨D, hDx⟩ := hD x hx
  rw [placeOrder_eq_of_isDivOf hU hDx V]
  exact hDx V t ht

theorem placeOrder_mul₂ {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (V : HPlace k F) :
    PlaceOrder₂ V (x * y) = PlaceOrder₂ V x + PlaceOrder₂ V y := by
  obtain ⟨D, hDx⟩ := hD x hx
  obtain ⟨E, hEy⟩ := hD y hy
  have h : IsDivOf k F (x * y) (D + E) := fun V t ht => by
    rw [map_mul, hDx V t ht, hEy V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
  rw [placeOrder_eq_of_isDivOf hU h, placeOrder_eq_of_isDivOf hU hDx, placeOrder_eq_of_isDivOf hU hEy, Finsupp.add_apply]

theorem placeOrder_zpow {x : F} (hx : x ≠ 0) (n : ℤ) (V : HPlace k F) :
    PlaceOrder₂ V (x ^ n) = n * PlaceOrder₂ V x := by
  obtain ⟨D, hDx⟩ := hD x hx
  have h : IsDivOf k F (x ^ n) (n • D) := fun V t ht => by
    rw [map_zpow₀, hDx V t ht, ← zpow_mul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [placeOrder_eq_of_isDivOf hU h, placeOrder_eq_of_isDivOf hU hDx, Finsupp.smul_apply, smul_eq_mul]

theorem placeOrder_pow {x : F} (hx : x ≠ 0) (n : ℕ) (V : HPlace k F) :
    PlaceOrder₂ V (x ^ n) = n * PlaceOrder₂ V x := by
  rw [← zpow_natCast, placeOrder_zpow hU hD hx]

theorem placeOrder_nonneg_iff_mem {x : F} (hx : x ≠ 0) (V : HPlace k F) : 0 ≤ PlaceOrder₂ V x ↔ x ∈ V.1 := by
  obtain ⟨t, ht⟩ := hU V
  have e := zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ ht) ht.1 (m := PlaceOrder₂ V x) (n := 0)
  rw [zpow_zero] at e
  rw [← V.1.valuation_le_one_iff, valuation_eq_zpow_placeOrder₂ hU hD hx V ht, e]

theorem inL_iff_neg_le_placeOrder (E : HDiv k F) {x : F} (hx : x ≠ 0) :
    InL E x ↔ ∀ V, -E V ≤ PlaceOrder₂ V x := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hU V
    have := h V t ht
    rwa [valuation_eq_zpow_placeOrder₂ hU hD hx V ht, zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ ht) ht.1] at this
  · intro h V t ht
    rw [valuation_eq_zpow_placeOrder₂ hU hD hx V ht, zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ ht) ht.1]
    exact h V

theorem placeOrder_of_isUnif {V : HPlace k F} {t : F} (ht : IsUnif V t) : PlaceOrder₂ V t = 1 := by
  have e : V.1.valuation t ^ (1 : ℤ) = V.1.valuation t ^ PlaceOrder₂ V t := by
    rw [zpow_one]; exact valuation_eq_zpow_placeOrder₂ hU hD (ne_zero_of_isUnif₁₄ ht) V ht
  exact (zpow_right_injective₀ (isUnif_valuation_pos₃ ht) (ne_of_lt ht.1) e).symm

theorem placeOrder_eq_zero_of_mem_of_inv_mem {x : F} (hx : x ≠ 0) (V : HPlace k F) (h1 : x ∈ V.1) (h2 : x⁻¹ ∈ V.1) :
    PlaceOrder₂ V x = 0 := by
  have a := (placeOrder_nonneg_iff_mem hU hD hx V).2 h1
  have b := (placeOrder_nonneg_iff_mem hU hD (inv_ne_zero hx) V).2 h2
  rw [← zpow_neg_one, placeOrder_zpow hU hD hx] at b
  omega

theorem placeOrder_algebraMap_const {c : k} (hc : c ≠ 0) (V : HPlace k F) : PlaceOrder₂ V (algebraMap k F c) = 0 := by
  have hc' : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  refine placeOrder_eq_zero_of_mem_of_inv_mem hU hD hc' V (V.2.1 c) ?_
  rw [← map_inv₀]; exact V.2.1 _

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_zero_function (E : HDiv k F) : InL E (0 : F) := fun V t _ => by
  rw [map_zero]; exact zero_le

theorem mem_riemannRochSpace_iff_inL₂ (E : HDiv k F) (x : F) : x ∈ LSp E ↔ InL E x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact inL_zero_function E
    | add a b _ _ ha hb =>
      intro V t ht
      exact le_trans (V.1.valuation.map_add a b) (max_le (ha V t ht) (hb V t ht))
    | smul c a _ ha =>
      intro V t ht
      rw [Algebra.smul_def, map_mul]
      exact le_trans (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))
        (ha V t ht)
  · intro h; exact Submodule.subset_span h

end

theorem order_eq_mul_order_of_nonneg_iff {R : Type} [Field R] (o₁ o₂ : R → ℤ)
    (m₁ : ∀ x y : R, x ≠ 0 → y ≠ 0 → o₁ (x * y) = o₁ x + o₁ y)
    (m₂ : ∀ x y : R, x ≠ 0 → y ≠ 0 → o₂ (x * y) = o₂ x + o₂ y)
    (z₁ : ∀ x : R, x ≠ 0 → ∀ n : ℤ, o₁ (x ^ n) = n * o₁ x)
    (z₂ : ∀ x : R, x ≠ 0 → ∀ n : ℤ, o₂ (x ^ n) = n * o₂ x)
    (hs : ∀ x : R, x ≠ 0 → (0 ≤ o₁ x ↔ 0 ≤ o₂ x)) {s : R} (s0 : s ≠ 0) (s1 : o₁ s = 1) :
    0 < o₂ s ∧ ∀ x : R, x ≠ 0 → o₂ x = o₂ s * o₁ x := by
  have hpos : 0 < o₂ s := by
    have a1 : 0 ≤ o₂ s := (hs s s0).1 (by rw [s1]; norm_num)
    have a2 : ¬ 0 ≤ o₂ (s ^ (-1 : ℤ)) := by
      intro h
      have := (hs _ (zpow_ne_zero _ s0)).2 h
      rw [z₁ s s0, s1] at this
      norm_num at this
    rw [z₂ s s0] at a2
    omega
  refine ⟨hpos, fun x hx => ?_⟩
  have sn0 : s ^ (-(o₁ x)) ≠ 0 := zpow_ne_zero _ s0
  have u0 : x * s ^ (-(o₁ x)) ≠ 0 := mul_ne_zero hx sn0
  have ou : o₁ (x * s ^ (-(o₁ x))) = 0 := by
    rw [m₁ _ _ hx sn0, z₁ _ s0, s1]; ring
  have b1 : 0 ≤ o₂ (x * s ^ (-(o₁ x))) := (hs _ u0).1 (by rw [ou])
  have b2 : 0 ≤ o₂ ((x * s ^ (-(o₁ x))) ^ (-1 : ℤ)) :=
    (hs _ (zpow_ne_zero _ u0)).1 (by rw [z₁ _ u0, ou]; norm_num)
  rw [z₂ _ u0] at b2
  have o2u : o₂ (x * s ^ (-(o₁ x))) = 0 := by omega
  have hx' : x = (x * s ^ (-(o₁ x))) * s ^ (o₁ x) := by
    rw [mul_assoc, ← zpow_add₀ s0, neg_add_cancel, zpow_zero, mul_one]
  have e := congrArg o₂ hx'
  rw [m₂ _ _ u0 (zpow_ne_zero _ s0), z₂ _ s0, o2u, zero_add] at e
  rw [e]; ring

end V
end PadicSections
