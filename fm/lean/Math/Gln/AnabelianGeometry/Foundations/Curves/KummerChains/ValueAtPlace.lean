import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PlaceValueInverse

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def vF (V : ValuationSubring F) (x : F) (c : Option k) : Prop :=
  match c with
  | some c' => V.valuation (x - algebraMap k F c') < 1
  | none => 1 < V.valuation x

theorem one_lt_iff (V : ValuationSubring F) (y : F) : 1 < V.valuation y ↔ y ∉ V := by
  rw [← not_le, V.valuation_le_one_iff]

theorem lt_one_iff (V : ValuationSubring F) (y : F) : V.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ V := by
  by_cases h : y = 0
  · subst h; simp
  · rw [← one_lt_iff, map_inv₀]
    simp only [h, false_or]
    have : 0 < V.valuation y := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h
    exact (one_lt_inv₀ this).symm


section
variable (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V)
include hk

theorem vc_one {d : k} (hd : d ≠ 0) : V.valuation (algebraMap k F d) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hk d)
  have h2 := (V.valuation_le_one_iff _).2 (hk d⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.valuation (algebraMap k F d) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (by simpa using hd)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

def trP (a : k) : Option k → Option k
  | some c => some (c - a)
  | none => none

theorem v_tr (a : k) (x : F) (s : Option k) : vF V (x - algebraMap k F a) (trP a s) ↔ vF V x s := by
  cases s with
  | none =>
    simp only [trP, vF, one_lt_iff]
    constructor
    · intro h hx; exact h (sub_mem hx (hk a))
    · intro h hx; apply h; simpa using add_mem hx (hk a)
  | some c =>
    simp only [trP, vF]
    have : x - algebraMap k F a - algebraMap k F (c - a) = x - algebraMap k F c := by
      rw [map_sub]; ring
    rw [this]

def scP (m : k) : Option k → Option k
  | some c => some (m * c)
  | none => none

theorem v_sc {m : k} (hm : m ≠ 0) (x : F) (s : Option k) :
    vF V (algebraMap k F m * x) (scP m s) ↔ vF V x s := by
  cases s with
  | none =>
    simp only [scP, vF, one_lt_iff]
    constructor
    · intro h hx; exact h (mul_mem (hk m) hx)
    · intro h hx; apply h
      have := mul_mem (hk m⁻¹) hx
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul] at this
  | some c =>
    simp only [scP, vF]
    have : algebraMap k F m * x - algebraMap k F (m * c) = algebraMap k F m * (x - algebraMap k F c) := by
      rw [map_mul]; ring
    rw [this, map_mul, vc_one V hk hm, one_mul]

theorem v_inv_aux {x : F} {d : k} (hd : d ≠ 0) (h : V.valuation (x - algebraMap k F d) < 1) :
    V.valuation (x⁻¹ - algebraMap k F d⁻¹) < 1 := by
  have h1 := vc_one V hk hd
  have hx1 : V.valuation x = 1 := by
    rw [← h1]; exact Valuation.map_eq_of_sub_lt _ (by rwa [h1])
  have hx : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hx1; exact zero_ne_one hx1
  have hd' : algebraMap k F d ≠ 0 := by simpa using hd
  have : x⁻¹ - algebraMap k F d⁻¹ = -(x - algebraMap k F d) * x⁻¹ * (algebraMap k F d)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [this, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hx1, h1]
  simpa using h

open Classical in
def projectiveLineInv : Option k → Option k
  | some c => if c = 0 then none else some c⁻¹
  | none => some 0

theorem v_inv {x : F} (hx : x ≠ 0) (s : Option k) : vF V x⁻¹ (projectiveLineInv s) ↔ vF V x s := by
  cases s with
  | none =>
    simp only [projectiveLineInv, vF, map_zero, sub_zero, lt_one_iff, one_lt_iff, inv_inv, inv_eq_zero, hx, false_or]
  | some c =>
    by_cases hc : c = 0
    · subst hc
      simp only [projectiveLineInv, vF, if_true, map_zero, sub_zero, lt_one_iff, one_lt_iff, hx, false_or]
    · simp only [projectiveLineInv, vF, hc, if_false]
      constructor
      · intro h
        have := v_inv_aux V hk (inv_ne_zero hc) h
        rwa [inv_inv, inv_inv] at this
      · exact v_inv_aux V hk hc
end

end PlaceValueInverse
end G
end PadicSections
