import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.Main
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.RiemannRochSpaceOrders
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_A
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (hF : IsFunField K L)
include hF

theorem ord_cst (Q : HPlace K L) {c : K} (hc : c ≠ 0) : ord Q (algebraMap K L c) = 0 := by
  obtain ⟨t, ht⟩ := exU hF Q
  exact ord_eq_of hF Q ((_root_.map_ne_zero _).2 hc) ht (by rw [cst_one Q hc, zpow_zero])

theorem ord_neg (Q : HPlace K L) (x : L) : ord Q (-x) = ord Q x := by
  by_cases hx : x = 0
  · subst hx; rw [neg_zero]
  obtain ⟨t, ht⟩ := exU hF Q
  exact ord_eq_of hF Q (neg_ne_zero.2 hx) ht (by rw [Valuation.map_neg, ord_spec hF Q hx ht])

theorem val_lt_of_ord_lt (Q : HPlace K L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h : ord Q x < ord Q y) :
    Q.1.valuation y < Q.1.valuation x := by
  obtain ⟨t, ht⟩ := exU hF Q
  rw [ord_spec hF Q hx ht, ord_spec hF Q hy ht]
  exact zpow_lt_zpow_right_of_lt_one₀ (ValuationOrderLemmas.val_pos ht) ht.1 h

theorem ord_add_eq (Q : HPlace K L) {x y : L} (hx : x ≠ 0) (h : y = 0 ∨ ord Q x < ord Q y) :
    x + y ≠ 0 ∧ ord Q (x + y) = ord Q x := by
  rcases h with h | h
  · subst h; rw [add_zero]; exact ⟨hx, rfl⟩
  by_cases hy : y = 0
  · subst hy; rw [add_zero]; exact ⟨hx, rfl⟩
  have hlt := val_lt_of_ord_lt hF Q hx hy h
  have hv : Q.1.valuation (x + y) = Q.1.valuation x := Valuation.map_add_eq_of_lt_left _ hlt
  have hxy : x + y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv
    exact (ne_of_gt (zero_lt_iff.2 (by simpa using hx))) hv.symm
  obtain ⟨t, ht⟩ := exU hF Q
  exact ⟨hxy, ord_eq_of hF Q hxy ht (by rw [hv, ord_spec hF Q hx ht])⟩

theorem isDivOf_iff {f : L} (hf : f ≠ 0) (D : HDiv K L) : IsDivOf K L f D ↔ ∀ Q, D Q = ord Q f := by
  constructor
  · intro h Q
    obtain ⟨t, ht⟩ := exU hF Q
    exact (ord_eq_of hF Q hf ht (h Q t ht)).symm
  · intro h Q t ht
    rw [ord_spec hF Q hf ht, h Q]

theorem ord_pos_of_val (Q : HPlace K L) {x : L} (hx : x ≠ 0) (h : Val Q x 0) : 0 < ord Q x := by
  have : Q.1.valuation x < 1 := by simpa [PadicSections.V.IsValueAtPlace] using h
  exact (ValuationOrderLemmas.lt_one_iff hF Q hx).1 this

theorem val_of_ord_pos (Q : HPlace K L) {x : L} (hx : x ≠ 0) (h : 0 < ord Q x) : Val Q x 0 := by
  show Q.1.valuation (x - algebraMap K L 0) < 1
  rw [map_zero, sub_zero]
  exact (ValuationOrderLemmas.lt_one_iff hF Q hx).2 h

end LtL_E3_A
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E3_A
open ValuationOrderLemmas (ord ord_spec ord_eq_of ord_mul ord_inv exU)
open LtL_E2_A WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (hF : IsFunField K L)
include hF

theorem pole_ord (Q : HPlace K L) {a : K} (ha : IsLegendreParameter a) {x y : L} (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap K L a))
    (hx : x ∉ Q.1) : x ≠ 0 ∧ y ≠ 0 ∧ 0 < ord Q (x / y) ∧ ord Q x = -2 * ord Q (x / y) ∧ ord Q y = -3 * ord Q (x / y) := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have hox : ord Q x < 0 := by
    by_contra h; exact hx ((ValuationOrderLemmas.le_one_iff hF Q hx0).2 (not_lt.1 h))
  obtain ⟨h1n, h1⟩ := ord_add_eq hF Q hx0 (y := -algebraMap K L 1)
    (Or.inr (by rw [ord_neg hF, ord_cst hF Q one_ne_zero]; exact hox))
  obtain ⟨h2n, h2⟩ := ord_add_eq hF Q hx0 (y := -algebraMap K L a)
    (Or.inr (by rw [ord_neg hF, ord_cst hF Q ha.2.1]; exact hox))
  rw [map_one, ← sub_eq_add_neg] at h1n h1
  rw [← sub_eq_add_neg] at h2n h2
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : x * (x - 1) * (x - algebraMap K L a) = 0 := by rw [← hxy]; ring
    exact mul_ne_zero (mul_ne_zero hx0 h1n) h2n this
  have hoy : 2 * ord Q y = 3 * ord Q x := by
    have e := congrArg (ord Q) hxy
    rw [pow_two, ord_mul hF Q hy0 hy0, ord_mul hF Q (mul_ne_zero hx0 h1n) h2n, ord_mul hF Q hx0 h1n, h1, h2] at e
    omega
  have hd : ord Q (x / y) = ord Q x - ord Q y := by
    rw [div_eq_mul_inv, ord_mul hF Q hx0 (inv_ne_zero hy0), ord_inv hF Q hy0]; ring
  refine ⟨hx0, hy0, ?_, ?_, ?_⟩ <;> omega

theorem y_mem (Q : HPlace K L) {a : K} {x y : L} (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap K L a)) (hx : x ∈ Q.1) :
    y ∈ Q.1 := by
  have hq : y ^ 2 ∈ Q.1 := by
    rw [hxy]
    exact Q.1.mul_mem _ _ (Q.1.mul_mem _ _ hx (Q.1.sub_mem hx Q.1.one_mem)) (Q.1.sub_mem hx (Q.2.1 a))
  rw [← Q.1.valuation_le_one_iff] at hq ⊢
  by_contra h
  push Not at h
  rw [map_pow, pow_two] at hq
  exact absurd (lt_of_lt_of_le h (le_mul_of_one_le_right' h.le)) (not_lt.2 hq)

variable [IsAlgClosed K]

theorem pointValue_eq_zero_iff_pole {a : K} (ha : IsLegendreParameter a) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (Q : HPlace K L) :
    vp a (.some x y h : PtL a L) Q = 0 ↔ x ∉ Q.1 := by
  constructor
  · intro h0 hx
    have hxy := LtL_E2_E.legendre_equation_of_nonsingular₂ h
    have hy := y_mem hF Q hxy hx
    have e : (⟨y, hy⟩ : Q.1) ^ 2 = ⟨x, hx⟩ * (⟨x, hx⟩ - 1) * (⟨x, hx⟩ - ⟨algebraMap K L a, Q.2.1 a⟩) := by
      apply Subtype.ext; simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one]; exact hxy
    have e2 := congrArg (rs hF Q) e
    rw [map_pow, map_mul, map_mul, map_sub, map_sub, map_one, rs_algebraMap₂] at e2
    have h' := LtL_E2_E.legendre_nonsingular_of_equation₃ ha e2
    rw [vp_some_of_val a Q h h' (val_rv₂ hF Q ⟨x, hx⟩) (val_rv₂ hF Q ⟨y, hy⟩)] at h0
    cases h0
  · intro hx
    unfold vp im; rw [dif_neg]
    rintro ⟨P', x0, y0, x1, y1, ⟨h0, e0⟩, s1, -⟩
    simp only [Point.some.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact hx (val_mem Q s1)

end LtL_E3_A
end PadicSections.G.LocalCurveModels
