import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Degree
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

lemma mi {x : F} : x ∈ v.integer ↔ v x ≤ 1 := Iff.rfl

lemma natC (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))

lemma ofN (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ v.integer := by
  rw [mi, ← Nat.cast_ofNat]; exact natC v n

lemma int2 {c1 c0 x : F} (h1 : v c1 ≤ 1) (h0 : v c0 ≤ 1) (h : x ^ 2 + c1 * x + c0 = 0) : v x ≤ 1 := by
  by_contra hx; push Not at hx
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy : v x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  have e : 1 + (c1 * x⁻¹ + c0 * x⁻¹ ^ 2) = 0 := by field_simp; linear_combination h
  have : v (c1 * x⁻¹ + c0 * x⁻¹ ^ 2) < 1 := by
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right h1 zero_le hy
    · rw [map_pow]; exact mul_lt_one_of_nonneg_of_lt_one_right h0 zero_le (pow_lt_one₀ zero_le hy two_ne_zero)
  have := v.map_one_add_of_lt this
  rw [e, map_zero] at this; exact zero_ne_one this

lemma valuation_le_one_of_monic_quartic {c3 c2 c1 c0 x : F} (h3 : v c3 ≤ 1) (h2 : v c2 ≤ 1) (h1 : v c1 ≤ 1) (h0 : v c0 ≤ 1)
    (h : x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : v x ≤ 1 := by
  by_contra hx; push Not at hx
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy : v x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  have e : 1 + (c3 * x⁻¹ + c2 * x⁻¹ ^ 2 + c1 * x⁻¹ ^ 3 + c0 * x⁻¹ ^ 4) = 0 := by
    field_simp; linear_combination h
  have t : ∀ c : F, v c ≤ 1 → ∀ n : ℕ, n ≠ 0 → v (c * x⁻¹ ^ n) < 1 := fun c hc n hn => by
    rw [map_mul, map_pow]; exact mul_lt_one_of_nonneg_of_lt_one_right hc zero_le (pow_lt_one₀ zero_le hy hn)
  have : v (c3 * x⁻¹ + c2 * x⁻¹ ^ 2 + c1 * x⁻¹ ^ 3 + c0 * x⁻¹ ^ 4) < 1 := by
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt ?_ (t _ h2 2 (by norm_num))) (t _ h1 3 (by norm_num)))
      (t _ h0 4 (by norm_num))
    simpa using t _ h3 1 one_ne_zero
  have := v.map_one_add_of_lt this
  rw [e, map_zero] at this; exact zero_ne_one this

lemma pow_one_iff {a : Γ} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with c | c | c
  · exact absurd h (pow_lt_one₀ zero_le c hn).ne
  · exact c
  · exact absurd h (one_lt_pow₀ c hn).ne'

lemma b_int {W : WeierstrassCurve F} (h : EllipticTateModule.IsIntegralUnitDiscriminant v W) :
    W.b₂ ∈ v.integer ∧ W.b₄ ∈ v.integer ∧ W.b₆ ∈ v.integer ∧ W.b₈ ∈ v.integer := by
  have := h.a₁; have := h.a₂; have := h.a₃; have := h.a₄; have := h.a₆
  have o2 := ofN v 2; have o4 := ofN v 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [b₂, b₄, b₆, b₈] <;>
    apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]

theorem integralModel_smul_variableChange {W : WeierstrassCurve F} {C : VariableChange F} (h : EllipticTateModule.IsIntegralUnitDiscriminant v W) (hu : v (C.u : F) = 1)
    (hr : v C.r ≤ 1) (hs : v C.s ≤ 1) (ht : v C.t ≤ 1) : EllipticTateModule.IsIntegralUnitDiscriminant v (C • W) := by
  have hu' : ((C.u⁻¹ : Fˣ) : F) ∈ v.integer := by
    rw [mi, Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  have := h.a₁; have := h.a₂; have := h.a₃; have := h.a₄; have := h.a₆
  have o2 := ofN v 2; have o3 := ofN v 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (mi v).1; rw [variableChange_a₁]; apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]
  · apply (mi v).1; rw [variableChange_a₂]; apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]
  · apply (mi v).1; rw [variableChange_a₃]; apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]
  · apply (mi v).1; rw [variableChange_a₄]; apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]
  · apply (mi v).1; rw [variableChange_a₆]; apply_rules [add_mem, sub_mem, mul_mem, pow_mem, neg_mem]
  · rw [variableChange_Δ, map_mul, h.Δ, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀, hu]; simp

theorem vc_int {W : WeierstrassCurve F} {C : VariableChange F} (h₀ : EllipticTateModule.IsIntegralUnitDiscriminant v W) (h₁ : EllipticTateModule.IsIntegralUnitDiscriminant v (C • W)) :
    v (C.u : F) = 1 ∧ v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1 := by
  set u : F := ((C.u : Fˣ) : F) with hu
  have u0 : u ≠ 0 := C.u.ne_zero
  have hD := h₁.Δ
  rw [variableChange_Δ, map_mul, h₀.Δ, mul_one, map_pow] at hD
  have hw : v ((C.u⁻¹ : Fˣ) : F) = 1 := pow_one_iff (by norm_num) hD
  have hv : v u = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hw; rw [← inv_inv (v u), hw, inv_one]
  have iu : ((C.u⁻¹ : Fˣ) : F) = u⁻¹ := Units.val_inv_eq_inv_val _
  obtain ⟨b2, b4, b6, b8⟩ := b_int v h₀
  obtain ⟨c2, c4, c6, c8⟩ := b_int v h₁
  have uI : u ∈ v.integer := (mi v).2 hv.le
  have e6 := variableChange_b₆ W C
  have e8 := variableChange_b₈ W C
  rw [iu] at e6 e8
  have hr : v C.r ≤ 1 := by
    rcases (natC v 2).lt_or_eq with h2 | h2
    ·
      have h3 : v (3 : F) = 1 := by
        have := v.map_one_add_of_lt h2; rw [← this]; norm_num
      have w3 : (3 : F) ≠ 0 := by intro e; rw [e, map_zero] at h3; exact zero_ne_one h3
      have i3 : (3 : F)⁻¹ ∈ v.integer := by rw [mi, map_inv₀, h3, inv_one]
      refine valuation_le_one_of_monic_quartic v (c3 := 3⁻¹ * W.b₂) (c2 := 3⁻¹ * (3 * W.b₄)) (c1 := 3⁻¹ * (3 * W.b₆))
        (c0 := 3⁻¹ * (W.b₈ - u ^ 8 * (C • W).b₈)) ?_ ?_ ?_ ?_ ?_
      · exact mul_mem i3 b2
      · exact mul_mem i3 (mul_mem (ofN v 3) b4)
      · exact mul_mem i3 (mul_mem (ofN v 3) b6)
      · exact mul_mem i3 (sub_mem b8 (mul_mem (pow_mem uI 8) c8))
      · rw [e8]; field_simp; ring
    · have h4 : v (4 : F) = 1 := by
        rw [show (4 : F) = 2 * 2 by norm_num, map_mul, show (2 : F) = ((2 : ℕ) : F) by norm_num, h2, one_mul]
      have w4 : (4 : F) ≠ 0 := by intro e; rw [e, map_zero] at h4; exact zero_ne_one h4
      have i4 : (4 : F)⁻¹ ∈ v.integer := by rw [mi, map_inv₀, h4, inv_one]
      refine valuation_le_one_of_monic_quartic v (c3 := 4⁻¹ * W.b₂) (c2 := 4⁻¹ * (2 * W.b₄)) (c1 := 4⁻¹ * (W.b₆ - u ^ 6 * (C • W).b₆))
        (c0 := 0) ?_ ?_ ?_ (by simp) ?_
      · exact mul_mem i4 b2
      · exact mul_mem i4 (mul_mem (ofN v 2) b4)
      · exact mul_mem i4 (sub_mem b6 (mul_mem (pow_mem uI 6) c6))
      · rw [e6]; field_simp; ring
  have rI : C.r ∈ v.integer := hr
  have hs : v C.s ≤ 1 := by
    have e := variableChange_a₂ W C; rw [iu] at e
    refine int2 v (c1 := W.a₁) (c0 := u ^ 2 * (C • W).a₂ - W.a₂ - 3 * C.r) h₀.a₁ ?_ ?_
    · exact sub_mem (sub_mem (mul_mem (pow_mem uI 2) ((mi v).2 h₁.a₂)) ((mi v).2 h₀.a₂)) (mul_mem (ofN v 3) rI)
    · rw [e]; field_simp; ring
  have ht : v C.t ≤ 1 := by
    have e := variableChange_a₆ W C; rw [iu] at e
    have := h₀.a₁; have := h₀.a₂; have := h₀.a₃; have := h₀.a₄; have := h₀.a₆
    refine int2 v (c1 := W.a₃ + C.r * W.a₁)
      (c0 := u ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ - C.r ^ 2 * W.a₂ - C.r ^ 3) ?_ ?_ ?_
    · exact add_mem h₀.a₃ (mul_mem rI h₀.a₁)
    · exact sub_mem (sub_mem (sub_mem (sub_mem (mul_mem (pow_mem uI 6) h₁.a₆) h₀.a₆) (mul_mem rI h₀.a₄))
        (mul_mem (pow_mem rI 2) h₀.a₂)) (pow_mem rI 3)
    · rw [e]; field_simp; ring
  exact ⟨hv, hr, hs, ht⟩

end TotallyRealModularity.PadicAlgClValuationRing
end
end
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

lemma dom {x y : F} (h : v y < v x) : v (x + y) = v x := v.map_add_eq_of_lt_left h

def fourTorsionModel (t : F) : WeierstrassCurve F := ⟨0, 1 - 2 * t, 0, t ^ 2, 0⟩

lemma fourTorsionModel_c4 (t : F) : (fourTorsionModel t).c₄ = 16 * (1 - 4 * t + t ^ 2) := by
  simp only [fourTorsionModel, c₄, b₂, b₄]; ring
lemma fourTorsionModel_discriminant (t : F) : (fourTorsionModel t).Δ = 16 * (t ^ 4 * (1 - 4 * t)) := by
  simp only [fourTorsionModel, Δ, b₂, b₄, b₆, b₈]; ring

theorem fourTorsionModel_good_of_j_integral (h2 : v 2 = 1) (t : F) (hΔ : (fourTorsionModel t).Δ ≠ 0) (hj : v ((fourTorsionModel t).c₄ ^ 3 / (fourTorsionModel t).Δ) ≤ 1) :
    EllipticTateModule.IsIntegralUnitDiscriminant v (fourTorsionModel t) := by
  have h16 : v (16 : F) = 1 := by rw [show (16 : F) = 2 ^ 4 by norm_num, map_pow, h2, one_pow]
  have h4 : v (4 : F) = 1 := by rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  have v4t : v (-(4 * t)) = v t := by rw [Valuation.map_neg, map_mul, h4, one_mul]
  rw [fourTorsionModel_discriminant] at hΔ hj
  rw [fourTorsionModel_c4] at hj
  set M := 1 - 4 * t with hM
  set N := 1 - 4 * t + t ^ 2 with hN
  have t0 : t ≠ 0 := fun e => hΔ (by rw [e]; ring)
  have M0 : M ≠ 0 := fun e => hΔ (by rw [e]; ring)
  have vt0 : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have vM0 : v M ≠ 0 := (v.ne_zero_iff).2 M0
  have key : v N ^ 3 ≤ v t ^ 4 * v M := by
    have e : v ((16 * N) ^ 3 / (16 * (t ^ 4 * M))) = v N ^ 3 / (v t ^ 4 * v M) := by
      simp only [map_div₀, map_pow, map_mul, h16, one_mul, mul_pow, one_pow]
    rw [e] at hj
    exact (div_le_one₀ (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero 4 vt0) vM0))).1 hj
  have eM : M = -(4 * t) + 1 := by rw [hM]; ring
  have eN : N = t ^ 2 + (-(4 * t) + 1) := by rw [hN]; ring
  have eN' : N = 1 + (t ^ 2 + -(4 * t)) := by rw [hN]; ring
  have eN'' : N = t ^ 2 + M := by rw [hN, hM]; ring
  have ht1 : v t ≤ 1 := by
    by_contra c; push Not at c
    have e1 : v M = v t := by
      rw [eM, dom v (by rw [v4t, map_one]; exact c), v4t]
    have e2 : v N = v t ^ 2 := by
      rw [eN, dom v, map_pow]
      rw [map_pow]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (by rw [map_one]; exact one_lt_pow₀ c two_ne_zero))
      rw [v4t, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans c) c
    rw [e1, e2, ← pow_mul, ← pow_succ] at key
    exact absurd key (not_le.2 (pow_lt_pow_right₀ c (by norm_num)))
  have ht : v t = 1 := by
    refine le_antisymm ht1 (not_lt.1 fun c => ?_)
    have e1 : v M = 1 := by
      rw [eM, add_comm, dom v, map_one]
      rw [map_one, v4t]; exact c
    have e2 : v N = 1 := by
      rw [eN', v.map_one_add_of_lt]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_pow]; exact pow_lt_one₀ zero_le c two_ne_zero
      · rw [v4t]; exact c
    rw [e1, e2, one_pow, mul_one] at key
    exact absurd key (not_le.2 (pow_lt_one₀ zero_le c (by norm_num)))
  have hM1 : v M = 1 := by
    have le : v M ≤ 1 := by
      rw [eM]; exact (v.map_add _ _).trans (max_le (by rw [v4t, ht]) (by simp))
    refine le_antisymm le (not_lt.1 fun c => ?_)
    have e2 : v N = 1 := by
      rw [eN'', dom v, map_pow, ht, one_pow]
      rw [map_pow, ht, one_pow]; exact c
    rw [e2, ht, one_pow, one_pow, one_mul] at key
    exact absurd key (not_le.2 c)
  refine ⟨by simp [fourTorsionModel], ?_, by simp [fourTorsionModel], ?_, by simp [fourTorsionModel], ?_⟩
  · show v (1 - 2 * t) ≤ 1
    rw [sub_eq_add_neg]; refine (v.map_add _ _).trans (max_le (by simp) ?_)
    rw [Valuation.map_neg, map_mul, h2, one_mul, ht]
  · show v (t ^ 2) ≤ 1
    rw [map_pow, ht, one_pow]
  · rw [fourTorsionModel_discriminant, map_mul, map_mul, map_pow, h16, ht, one_pow, one_mul, one_mul]; exact hM1

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] [CharZero F]

def mk0' (z : F) : Fˣ := if h : z = 0 then 1 else Units.mk0 z h
lemma mk0'_val {z : F} (h : z ≠ 0) : (mk0' z : F) = z := by simp [mk0', h]

def sl (W : WeierstrassCurve F) (x y : F) : F :=
  (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)
def ex (W : WeierstrassCurve F) (x y : F) : F := sl W x y ^ 2 + W.a₁ * sl W x y - W.a₂ - 2 * x

structure D4 (W : WeierstrassCurve F) (x y : F) : Prop where
  eq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0
  two : 2 * (sl W x y * (ex W x y - x) + y) + W.a₁ * ex W x y + W.a₃ = 0

def C4 (W : WeierstrassCurve F) (x y : F) : VariableChange F :=
  ⟨mk0' (sl W x y + W.a₁ / 2), ex W x y, -W.a₁ / 2, -(W.a₁ * ex W x y) / 2 - W.a₃ / 2⟩

lemma cubic_root_of_tangent_line (X Y m e p2 p4 p6 : F) (h1 : Y ^ 2 = X ^ 3 + p2 * X ^ 2 + p4 * X + p6)
    (h2 : 2 * m * Y = 3 * X ^ 2 + 2 * p2 * X + p4) (h3 : e = m ^ 2 - p2 - 2 * X) (h4 : m * (e - X) + Y = 0) :
    e ^ 3 + p2 * e ^ 2 + p4 * e + p6 = 0 ∧ (X - e) * (p4 + 2 * p2 * e + 3 * e ^ 2 - (X - e) ^ 2) = 0 := by
  have h5 : e ^ 3 + p2 * e ^ 2 + p4 * e + p6 = 0 := by
    linear_combination (m * (e - X) + Y) * h4 - h1 - (e - X) * h2 + (e - X) ^ 2 * h3
  exact ⟨h5, by linear_combination -h1 + (Y - m * (e - X)) * h4 - h5 - (X - e) ^ 2 * h3⟩

lemma variableChange_c4_cube_div_discriminant (W : WeierstrassCurve F) (C : VariableChange F) : (C • W).c₄ ^ 3 / (C • W).Δ = W.c₄ ^ 3 / W.Δ := by
  rw [variableChange_c₄, variableChange_Δ]
  have : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [mul_pow, ← pow_mul]
  by_cases hΔ : W.Δ = 0
  · simp [hΔ]
  · field_simp; ring

theorem C4_smul {W : WeierstrassCurve F} {x y : F} (d : D4 W x y) :
    ∃ t : F, C4 W x y • W = fourTorsionModel t := by
  obtain ⟨m, hm⟩ : ∃ m, m = sl W x y + W.a₁ / 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ex W x y := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y + (W.a₁ * x + W.a₃) / 2 := ⟨_, rfl⟩
  have hD := d.ne
  have hsl : sl W x y * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [sl, div_mul_cancel₀ _ hD]
  have h1 : Y ^ 2 = x ^ 3 + (W.a₂ + W.a₁ ^ 2 / 4) * x ^ 2 + (W.a₄ + W.a₁ * W.a₃ / 2) * x
      + (W.a₆ + W.a₃ ^ 2 / 4) := by rw [hY]; linear_combination d.eq
  have h2' : 2 * m * Y = 3 * x ^ 2 + 2 * (W.a₂ + W.a₁ ^ 2 / 4) * x + (W.a₄ + W.a₁ * W.a₃ / 2) := by
    rw [hm, hY]; linear_combination hsl
  have h3 : e = m ^ 2 - (W.a₂ + W.a₁ ^ 2 / 4) - 2 * x := by rw [he, hm, ex]; ring
  have h4 : m * (e - x) + Y = 0 := by rw [hm, hY, he]; linear_combination d.two / 2
  obtain ⟨f0, fB⟩ := cubic_root_of_tangent_line x Y m e _ _ _ h1 h2' h3 h4
  have Y0 : Y ≠ 0 := fun h => hD (by rw [hY] at h; linear_combination 2 * h)
  have m0 : m ≠ 0 := fun h => Y0 (by linear_combination h4 - (e - x) * h)
  have a0 : x - e ≠ 0 := fun h => Y0 (by linear_combination h4 + m * h)
  have hB : W.a₄ + W.a₁ * W.a₃ / 2 + 2 * (W.a₂ + W.a₁ ^ 2 / 4) * e + 3 * e ^ 2 = (x - e) ^ 2 := by
    have := (mul_eq_zero.1 fB).resolve_left a0; linear_combination this
  refine ⟨(x - e) / m ^ 2, ?_⟩
  have hu : ((C4 W x y).u : F) = m := by rw [hm]; exact mk0'_val (hm ▸ m0)
  ext
  · rw [variableChange_a₁, Units.val_inv_eq_inv_val, hu]; simp [C4, fourTorsionModel]; right; ring
  · rw [variableChange_a₂, Units.val_inv_eq_inv_val, hu]; simp only [C4, fourTorsionModel]; rw [← he]
    field_simp; linear_combination 4 * h3
  · rw [variableChange_a₃, Units.val_inv_eq_inv_val, hu]; simp only [C4, fourTorsionModel]; rw [← he]; field_simp; ring
  · rw [variableChange_a₄, Units.val_inv_eq_inv_val, hu]; simp only [C4, fourTorsionModel]; rw [← he]
    field_simp; linear_combination 2 * hB
  · rw [variableChange_a₆, Units.val_inv_eq_inv_val, hu]; simp only [C4, fourTorsionModel]; rw [← he]
    field_simp; linear_combination 4 * f0

theorem good_model_of_order_four {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (h2 : v 2 = 1)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hj : v (W.c₄ ^ 3 / W.Δ) ≤ 1) {x y : F} (d : D4 W x y) :
    EllipticTateModule.IsIntegralUnitDiscriminant v (C4 W x y • W) := by
  obtain ⟨t, ht⟩ := C4_smul d
  rw [ht]; refine fourTorsionModel_good_of_j_integral v h2 t ?_ ?_
  · rw [← ht, variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  · rw [← ht, variableChange_c4_cube_div_discriminant]; exact hj

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

def deuringModel (c w : F) : WeierstrassCurve F := ⟨c, 0, w, 0, 0⟩

lemma deuringModel_c4 (c w : F) : (deuringModel c w).c₄ = c * (c ^ 3 - 24 * w) := by
  simp only [deuringModel, c₄, b₂, b₄]; ring
lemma deuringModel_Δ (c w : F) : (deuringModel c w).Δ = w ^ 3 * (c ^ 3 - 27 * w) := by
  simp only [deuringModel, Δ, b₂, b₄, b₆, b₈]; ring

lemma dom' {x y : F} (h : v y < v x) : v (x + y) = v x := v.map_add_eq_of_lt_left h

theorem deuringModel_good (h3 : v 3 = 1) (c w : F) (hrel : 3 * w + c ^ 2 + 3 * c + 3 = 0) (hΔ : (deuringModel c w).Δ ≠ 0)
    (hj : v ((deuringModel c w).c₄ ^ 3 / (deuringModel c w).Δ) ≤ 1) : EllipticTateModule.IsIntegralUnitDiscriminant v (deuringModel c w) := by
  rw [deuringModel_Δ] at hΔ hj
  rw [deuringModel_c4] at hj
  have w0 : w ≠ 0 := fun e => hΔ (by rw [e]; ring)
  have M0 : c ^ 3 - 27 * w ≠ 0 := fun e => hΔ (by rw [e]; ring)
  have vw0 : v w ≠ 0 := (v.ne_zero_iff).2 w0
  have vM0 : v (c ^ 3 - 27 * w) ≠ 0 := (v.ne_zero_iff).2 M0
  have h27 : v (27 : F) = 1 := by rw [show (27 : F) = 3 ^ 3 by norm_num, map_pow, h3, one_pow]
  have h24 : v (24 : F) ≤ 1 := by
    rw [show (24 : F) = 3 * 8 by norm_num, map_mul, h3, one_mul]; exact (mi v).1 (ofN v 8)
  have key : v c ^ 3 * v (c ^ 3 - 24 * w) ^ 3 ≤ v w ^ 3 * v (c ^ 3 - 27 * w) := by
    have e : v ((c * (c ^ 3 - 24 * w)) ^ 3 / (w ^ 3 * (c ^ 3 - 27 * w))) =
        v c ^ 3 * v (c ^ 3 - 24 * w) ^ 3 / (v w ^ 3 * v (c ^ 3 - 27 * w)) := by
      simp only [map_div₀, map_pow, map_mul, mul_pow]
    rw [e] at hj
    exact (div_le_one₀ (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero 3 vw0) vM0))).1 hj
  have e3w : 3 * w = -(c ^ 2 + (3 * c + 3)) := by linear_combination hrel
  have v3w : v (3 * w) = v w := by rw [map_mul, h3, one_mul]
  have v24 : ∀ z : F, v (-(24 * z)) ≤ v z := fun z => by
    rw [Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' h24
  have v27 : ∀ z : F, v (-(27 * z)) = v z := fun z => by rw [Valuation.map_neg, map_mul, h27, one_mul]
  have hc : v c ≤ 1 := by
    by_contra h; push Not at h
    have s1 : v (3 * c + 3) ≤ v c := by
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul, h3, one_mul]
      · rw [h3]; exact h.le
    have s2 : v c < v (c ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans h) h
    have ew : v w = v c ^ 2 := by
      rw [← v3w, e3w, Valuation.map_neg, dom' v (s1.trans_lt s2), map_pow]
    have s3 : v w < v (c ^ 3) := by
      rw [ew, map_pow]; exact pow_lt_pow_right₀ h (by norm_num)
    have e1 : v (c ^ 3 - 24 * w) = v c ^ 3 := by
      rw [sub_eq_add_neg, dom' v ((v24 w).trans_lt s3), map_pow]
    have e2 : v (c ^ 3 - 27 * w) = v c ^ 3 := by
      rw [sub_eq_add_neg, dom' v (by rw [v27]; exact s3), map_pow]
    rw [e1, e2, ew] at key
    have k2 : v c ^ 12 ≤ v c ^ 9 := by simpa only [← pow_mul, ← pow_add] using key
    exact absurd k2 (not_le.2 (pow_lt_pow_right₀ h (by norm_num)))
  have hw1 : v w ≤ 1 := by
    rw [← v3w, e3w, Valuation.map_neg]
    refine (v.map_add _ _).trans (max_le ?_ ((v.map_add _ _).trans (max_le ?_ ?_)))
    · rw [map_pow]; exact pow_le_one₀ zero_le hc
    · rw [map_mul, h3, one_mul]; exact hc
    · rw [h3]
  have hw : v w = 1 := by
    refine le_antisymm hw1 (not_lt.1 fun h => ?_)
    have hc1 : v c = 1 := by
      refine le_antisymm hc (not_lt.1 fun hc' => ?_)
      have : v (3 * w) = 1 := by
        have e : c ^ 2 + (3 * c + 3) = 3 + (c ^ 2 + 3 * c) := by ring
        rw [e3w, Valuation.map_neg, e, dom' v, h3]
        rw [h3]; refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_pow]; exact pow_lt_one₀ zero_le hc' two_ne_zero
        · rw [map_mul, h3, one_mul]; exact hc'
      rw [v3w] at this; exact absurd this h.ne
    have s3 : v w < v (c ^ 3) := by rw [map_pow, hc1, one_pow]; exact h
    have e1 : v (c ^ 3 - 24 * w) = 1 := by
      rw [sub_eq_add_neg, dom' v ((v24 w).trans_lt s3), map_pow, hc1, one_pow]
    have e2 : v (c ^ 3 - 27 * w) = 1 := by
      rw [sub_eq_add_neg, dom' v (by rw [v27]; exact s3), map_pow, hc1, one_pow]
    rw [e1, e2, hc1] at key; simp only [one_pow, mul_one] at key
    exact absurd key (not_le.2 (pow_lt_one₀ zero_le h (by norm_num)))
  have hM : v (c ^ 3 - 27 * w) = 1 := by
    have le : v (c ^ 3 - 27 * w) ≤ 1 := by
      rw [sub_eq_add_neg]; refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hc
      · rw [v27, hw]
    refine le_antisymm le (not_lt.1 fun h => ?_)
    have e1 : v (c ^ 3 - 24 * w) = 1 := by
      have : c ^ 3 - 24 * w = 3 * w + (c ^ 3 - 27 * w) := by ring
      rw [this, dom' v (by rw [v3w, hw]; exact h), v3w, hw]
    rw [e1, hw] at key; simp only [one_pow, mul_one, one_mul] at key
    have hc3 : v (c ^ 3) < 1 := by rw [map_pow]; exact key.trans_lt h
    have : v (c ^ 3 - 27 * w) = 1 := by
      rw [sub_eq_add_neg, add_comm, dom' v (by rw [v27, hw]; exact hc3), v27, hw]
    exact absurd this h.ne
  refine ⟨hc, by simp [deuringModel], hw1, by simp [deuringModel], by simp [deuringModel], ?_⟩
  rw [deuringModel_Δ, map_mul, map_pow, hw, one_pow, one_mul, hM]

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] [CharZero F]

structure Q3 (W : WeierstrassCurve F) (x y : F) : Prop where
  eq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
  ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0
  ex : ex W x y = x

lemma sl_mul {W : WeierstrassCurve F} {x y : F} (h : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    sl W x y * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  rw [sl, div_mul_cancel₀ _ h]

lemma orderThree_translate {W : WeierstrassCurve F} {x y : F} (r s t : F) (h : Q3 W x y) :
    Q3 ((⟨1, r, s, t⟩ : VariableChange F) • W) (x - r) (y - s * (x - r) - t) := by
  have hD : 2 * (y - s * (x - r) - t) + ((⟨1, r, s, t⟩ : VariableChange F) • W).a₁ * (x - r)
      + ((⟨1, r, s, t⟩ : VariableChange F) • W).a₃ = 2 * y + W.a₁ * x + W.a₃ := by
    rw [variableChange_a₁, variableChange_a₃]; simp; ring
  have hs : sl ((⟨1, r, s, t⟩ : VariableChange F) • W) (x - r) (y - s * (x - r) - t) = sl W x y - s := by
    rw [sl, hD, div_eq_iff h.ne]
    have := sl_mul h.ne
    rw [variableChange_a₁, variableChange_a₂, variableChange_a₄]; simp
    linear_combination -this
  refine ⟨?_, by rw [hD]; exact h.ne, ?_⟩
  · rw [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆]; simp
    linear_combination h.eq
  · have := h.ex
    rw [ex] at this ⊢; rw [hs, variableChange_a₁, variableChange_a₂]; simp
    linear_combination this

lemma threeDivisionPolynomial_eq_zero {W : WeierstrassCurve F} (h2 : W.a₂ = 0) (h4 : W.a₄ = 0) (h6 : W.a₆ = 0) {X Y : F} (h : Q3 W X Y)
    (hX : X ≠ 0) : 3 * X ^ 3 + W.a₁ ^ 2 * X ^ 2 + 3 * W.a₁ * W.a₃ * X + 3 * W.a₃ ^ 2 = 0 := by
  have hs := sl_mul h.ne
  have he := h.ex
  have hc := h.eq
  rw [ex] at he
  rw [h2, h4, h6] at hc; rw [h2, h4] at hs; rw [h2] at he
  set m := sl W X Y
  set D := 2 * Y + W.a₁ * X + W.a₃
  have hN : (3 * X ^ 2 - W.a₁ * Y) ^ 2 + W.a₁ * (3 * X ^ 2 - W.a₁ * Y) * D - 3 * X * D ^ 2 = 0 := by
    have e : 3 * X ^ 2 - W.a₁ * Y = m * D := by linear_combination -hs
    rw [e]; linear_combination D ^ 2 * he
  have : X * (3 * X ^ 3 + W.a₁ ^ 2 * X ^ 2 + 3 * W.a₁ * W.a₃ * X + 3 * W.a₃ ^ 2) = 0 := by
    linear_combination -hN - (W.a₁ ^ 2 + 12 * X) * hc
  exact (mul_eq_zero.1 this).resolve_left hX

def C3 (W : WeierstrassCurve F) (x₀ y₀ x₁ : F) : VariableChange F :=
  ⟨mk0' ((2 * y₀ + W.a₁ * x₀ + W.a₃) / (x₁ - x₀)), x₀, sl W x₀ y₀, y₀⟩

theorem C3_smul {W : WeierstrassCurve F} {x₀ y₀ x₁ y₁ : F} (h₀ : Q3 W x₀ y₀) (h₁ : Q3 W x₁ y₁) (hx : x₁ ≠ x₀) :
    ∃ c w : F, C3 W x₀ y₀ x₁ • W = deuringModel c w ∧ 3 * w + c ^ 2 + 3 * c + 3 = 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = sl W x₀ y₀ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 2 * y₀ + W.a₁ * x₀ + W.a₃ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = x₁ - x₀ := ⟨_, rfl⟩
  have X0 : X ≠ 0 := hX ▸ sub_ne_zero.2 hx
  have β0 : β ≠ 0 := hβ ▸ h₀.ne
  obtain ⟨T, hT⟩ : ∃ T : VariableChange F, T = ⟨1, x₀, ℓ, y₀⟩ := ⟨_, rfl⟩
  have hs := sl_mul h₀.ne
  have he := h₀.ex
  rw [ex] at he
  rw [← hℓ] at hs he
  have W' : T • W = ⟨W.a₁ + 2 * ℓ, 0, β, 0, 0⟩ := by
    ext
    · rw [variableChange_a₁]; simp [hT]
    · rw [variableChange_a₂]; simp [hT]; linear_combination -he
    · rw [variableChange_a₃]; simp [hT, hβ]; ring
    · rw [variableChange_a₄]; simp [hT]; linear_combination -hs
    · rw [variableChange_a₆]; simp [hT]; linear_combination -h₀.eq
  have q := orderThree_translate x₀ ℓ y₀ h₁
  rw [← hT, W', ← hX] at q
  have ψ := threeDivisionPolynomial_eq_zero rfl rfl rfl q X0
  simp only at ψ
  have hC : C3 W x₀ y₀ x₁ = (⟨mk0' (β / X), 0, 0, 0⟩ : VariableChange F) * T := by
    rw [hT]; ext <;> simp [C3, VariableChange.mul_def, hβ, hX, hℓ]
  refine ⟨(W.a₁ + 2 * ℓ) * X / β, X ^ 3 / β ^ 2, ?_, ?_⟩
  · rw [hC, mul_smul, W']
    have hu : ((mk0' (β / X) : Fˣ) : F) = β / X := mk0'_val (div_ne_zero β0 X0)
    ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_inv_eq_inv_val, hu, deuringModel] <;> field_simp <;> ring
  · field_simp; linear_combination ψ

theorem good_model_of_order_three {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (h3 : v 3 = 1)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hj : v (W.c₄ ^ 3 / W.Δ) ≤ 1) {x₀ y₀ x₁ y₁ : F}
    (h₀ : Q3 W x₀ y₀) (h₁ : Q3 W x₁ y₁) (hx : x₁ ≠ x₀) : EllipticTateModule.IsIntegralUnitDiscriminant v (C3 W x₀ y₀ x₁ • W) := by
  obtain ⟨c, w, hc, hr⟩ := C3_smul h₀ h₁ hx
  rw [hc]; refine deuringModel_good v h3 c w hr ?_ ?_
  · rw [← hc, variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  · rw [← hc, variableChange_c4_cube_div_discriminant]; exact hj

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {K L : Fld} {O : ValuationSubring Qb} {P : Ideal Zb}

structure Reps (K L : Fld) (T : Finset G) : Prop where
  mem : ∀ τ ∈ T, τ ∈ Gal K
  ex : ∀ σ ∈ Gal K, ∃ τ ∈ T, ∀ x ∈ L, σ x = τ x
  inj : ∀ τ ∈ T, ∀ τ' ∈ T, (∀ x ∈ L, τ x = τ' x) → τ = τ'

theorem reps_exists (K L : Fld) [FiniteDimensional ℚ L] : ∃ T, Reps K L T := by
  let f : G → (L →ₐ[ℚ] Qb) := fun σ => (σ : Qb →ₐ[ℚ] Qb).comp L.val
  let g : (L →ₐ[ℚ] Qb) → G := fun φ => if h : ∃ σ ∈ Gal K, f σ = φ then h.choose else 1
  have hg : ∀ σ ∈ Gal K, g (f σ) ∈ Gal K ∧ f (g (f σ)) = f σ := fun σ hσ => by
    have h : ∃ σ' ∈ Gal K, f σ' = f σ := ⟨σ, hσ, rfl⟩
    simp only [g, dif_pos h]; exact h.choose_spec
  have hf : ∀ σ τ, f σ = f τ ↔ ∀ x ∈ L, σ x = τ x := fun σ τ => ⟨fun e x hx => by
      have := congrArg (fun φ => φ ⟨x, hx⟩) e; exact this,
    fun e => by ext x; exact e x x.2⟩
  let S : Finset (L →ₐ[ℚ] Qb) := (Set.toFinite {φ | ∃ σ ∈ Gal K, f σ = φ}).toFinset
  refine ⟨S.image g, ⟨?_, ?_, ?_⟩⟩
  · intro τ hτ
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨σ, hσ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hφ
    exact (hg σ hσ).1
  · intro σ hσ
    refine ⟨g (f σ), Finset.mem_image.2 ⟨f σ, (Set.Finite.mem_toFinset _).2 ⟨σ, hσ, rfl⟩, rfl⟩, ?_⟩
    exact fun x hx => ((hf _ _).1 (hg σ hσ).2 x hx).symm
  · intro τ hτ τ' hτ' e
    obtain ⟨_, hφ, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨_, hφ', rfl⟩ := Finset.mem_image.1 hτ'
    obtain ⟨σ, hσ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hφ
    obtain ⟨σ', hσ', rfl⟩ := (Set.Finite.mem_toFinset _).1 hφ'
    have : f σ = f σ' := by rw [← (hg σ hσ).2, ← (hg σ' hσ').2]; exact (hf _ _).2 e
    rw [this]

def rp {T : Finset G} (hR : Reps K L T) (σ : G) : G := if h : σ ∈ Gal K then (hR.ex σ h).choose else 1

lemma representative_spec {T : Finset G} (hR : Reps K L T) {σ : G} (h : σ ∈ Gal K) :
    rp hR σ ∈ T ∧ ∀ x ∈ L, σ x = rp hR σ x := by
  simp only [rp, dif_pos h]; exact (hR.ex σ h).choose_spec

lemma nrm (hG : GalOver K L) {σ : G} (hσ : σ ∈ Gal K) {x : Qb} (hx : x ∈ L) : σ x ∈ L :=
  mem_of_fixed fun h hh => by
    have m : σ⁻¹ * h * σ ∈ Gal L := by simpa using hG.2 σ⁻¹ (inv_mem hσ) h hh
    have e := mem_Gal.1 m x hx
    calc h (σ x) = σ ((σ⁻¹ * h * σ) x) := by simp [AlgEquiv.mul_apply]
      _ = σ x := by rw [e]

def tr (T : Finset G) (x : Qb) : Qb := ∑ τ ∈ T, τ x

theorem tr_mem {T : Finset G} (hR : Reps K L T) (hG : GalOver K L) {x : Qb} (hx : x ∈ L) : tr T x ∈ K := by
  refine mem_of_fixed fun g hg => ?_
  simp only [tr, map_sum]
  refine Finset.sum_nbij' (fun τ => rp hR (g * τ)) (fun τ => rp hR (g⁻¹ * τ)) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ; exact (representative_spec hR (mul_mem hg (hR.mem τ hτ))).1
  · intro τ hτ; exact (representative_spec hR (mul_mem (inv_mem hg) (hR.mem τ hτ))).1
  · intro τ hτ
    have h1 := representative_spec hR (mul_mem hg (hR.mem τ hτ))
    have h2 := representative_spec hR (mul_mem (inv_mem hg) (hR.mem _ h1.1))
    refine hR.inj _ h2.1 _ hτ fun y hy => ?_
    rw [← h2.2 y hy, AlgEquiv.mul_apply, ← h1.2 y hy, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  · intro τ hτ
    have h1 := representative_spec hR (mul_mem (inv_mem hg) (hR.mem τ hτ))
    have h2 := representative_spec hR (mul_mem hg (hR.mem _ h1.1))
    refine hR.inj _ h2.1 _ hτ fun y hy => ?_
    rw [← h2.2 y hy, AlgEquiv.mul_apply, ← h1.2 y hy, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]
  · intro τ hτ
    rw [← (representative_spec hR (mul_mem hg (hR.mem τ hτ))).2 x hx, AlgEquiv.mul_apply]

lemma tr_fix {T : Finset G} (hR : Reps K L T) (hG : GalOver K L) {x : Qb} (hx : x ∈ L) {σ : G} (hσ : σ ∈ Gal K) :
    σ (tr T x) = tr T x := mem_Gal.1 hσ _ (tr_mem hR hG hx)

def ConjugateIntegralSubmonoid (K L : Fld) (O : ValuationSubring Qb) : Submonoid Qb where
  carrier := {z | z ∈ L ∧ ∀ σ ∈ Gal K, σ z ∈ O}
  one_mem' := ⟨L.one_mem, fun σ _ => by simpa using O.one_mem⟩
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, fun σ hσ => by
    rw [map_mul]; exact mul_mem (ha.2 σ hσ) (hb.2 σ hσ)⟩

def chi {τ : G} (hτ : τ ∈ Gal K) : ConjugateIntegralSubmonoid K L O →* ResidueField O where
  toFun z := residue O ⟨τ z, z.2.2 τ hτ⟩
  map_one' := by simp only [OneMemClass.coe_one, map_one]; rfl
  map_mul' a b := by
    rw [← map_mul]; congr 1; ext; simp

lemma res_eq_zero {x : Qb} (hx : x ∈ O) : residue O ⟨x, hx⟩ = 0 ↔ O.valuation x < 1 := by
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

lemma res_ne_zero {x : Qb} (hx : x ∈ O) : residue O ⟨x, hx⟩ ≠ 0 ↔ O.valuation x = 1 := by
  rw [Ne, res_eq_zero, not_lt]
  exact ⟨fun h => le_antisymm ((O.valuation_le_one_iff x).2 hx) h, fun h => h.ge⟩

theorem chi_inj (hP : P.IsMaximal) (hO : EllipticTateModule.IsValuationRingOf O P) (hKL : K ≤ L) {T : Finset G} (hR : Reps K L T)
    (hG : GalOver K L) (hI : Ine P ⊓ Gal K ≤ Gal L) :
    Function.Injective (fun i : T => (chi (L := L) (O := O) (hR.mem i i.2) : ConjugateIntegralSubmonoid K L O →* ResidueField O)) := by
  rintro ⟨τ, hτ⟩ ⟨τ', hτ'⟩ e
  simp only at e
  have hk := hR.mem τ hτ
  have hk' := hR.mem τ' hτ'
  set g := τ' * τ⁻¹
  have gK : g ∈ Gal K := mul_mem hk' (inv_mem hk)
  have key : ∀ a : NumberField.RingOfIntegers L,
      g • algebraMap (NumberField.RingOfIntegers L) Zb a - algebraMap (NumberField.RingOfIntegers L) Zb a ∈ P := by
    intro a
    set A : Zb := algebraMap (NumberField.RingOfIntegers L) Zb a
    have hA : (A : Qb) ∈ L := by rw [coe_alg]; exact (a : L).2
    have wM : τ⁻¹ (A : Qb) ∈ ConjugateIntegralSubmonoid K L O := ⟨nrm hG (inv_mem hk) hA, fun σ hσ => by
      rw [← AlgEquiv.mul_apply, ← coe_smul]; exact (hO _).1⟩
    have := DFunLike.congr_fun e ⟨_, wM⟩
    simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [← sub_eq_zero, ← map_sub] at this
    have h2 : τ' (τ⁻¹ (A : Qb)) = ((g • A : Zb) : Qb) := by rw [coe_smul, AlgEquiv.mul_apply]
    have h1 : τ (τ⁻¹ (A : Qb)) = (A : Qb) := by simp
    have := (residue_eq_zero_iff _).1 this
    rw [ValuationSubring.valuation_lt_one_iff] at this
    simp only [h1, h2] at this
    have m : A - g • A ∈ P := ((hO _).2).2 (by simpa using this)
    rw [← neg_sub]; exact P.neg_mem m
  obtain ⟨h, hL, hgh⟩ := exists_mul_mem_inertia₄ L P g key
  have : g * h ∈ Gal L := hI ⟨hgh, mul_mem gK (Gal_anti hKL hL)⟩
  have gL : g ∈ Gal L := by simpa using mul_mem this (inv_mem hL)
  refine Subtype.ext (hR.inj τ hτ τ' hτ' fun x hx => ?_)
  have := mem_Gal.1 gL _ (nrm hG hk hx)
  rw [← this]; simp [g, AlgEquiv.mul_apply]

end TotallyRealModularity.PadicAlgClValuationRing

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {K L : Fld} {O : ValuationSubring Qb} {P : Ideal Zb} {T : Finset G}

structure Unr (K L : Fld) (O : ValuationSubring Qb) (P : Ideal Zb) (T : Finset G) : Prop where
  max : P.IsMaximal
  ctr : EllipticTateModule.IsValuationRingOf O P
  le : K ≤ L
  gal : GalOver K L
  ine : Ine P ⊓ Gal K ≤ Gal L
  reps : Reps K L T

theorem exists_sum_residueCharacters_dedekind (h : Unr K L O P T) (c : T → ResidueField O) (hc : ∃ i, c i ≠ 0) :
    ∃ z : ConjugateIntegralSubmonoid K L O, ∑ i : T, c i * chi (L := L) (O := O) (h.reps.mem i i.2) z ≠ 0 := by
  by_contra H; push Not at H
  have hli := (linearIndependent_monoidHom (ConjugateIntegralSubmonoid K L O) (ResidueField O)).comp _
    (chi_inj h.max h.ctr h.le h.reps h.gal h.ine)
  have := Fintype.linearIndependent_iff.1 hli c (funext fun z => by
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    exact H z)
  obtain ⟨i, hi⟩ := hc; exact hi (this i)

lemma mem_of_v {x : Qb} (h : O.valuation x = 1) : x ∈ O := (O.valuation_le_one_iff x).1 h.le

theorem unit_step (h : Unr K L O P T) {u₁ : Qb} (h0 : u₁ ≠ 0)
    (hv : ∀ σ ∈ Gal K, O.valuation (σ u₁) = O.valuation u₁) :
    ∃ z ∈ ConjugateIntegralSubmonoid K L O, O.valuation (tr T (z * u₁) / u₁) = 1 := by
  have vq : ∀ i : T, O.valuation ((i : G) u₁ / u₁) = 1 := fun i => by
    rw [map_div₀, hv _ (h.reps.mem i i.2), div_self ((O.valuation.ne_zero_iff).2 h0)]
  let c : T → ResidueField O := fun i => residue O ⟨_, mem_of_v (vq i)⟩
  have hc : ∃ i, c i ≠ 0 := by
    by_cases hT : T.Nonempty
    · obtain ⟨τ, hτ⟩ := hT; exact ⟨⟨τ, hτ⟩, (res_ne_zero _).2 (vq _)⟩
    · exfalso
      obtain ⟨τ, hτ, -⟩ := h.reps.ex 1 (one_mem _)
      exact hT ⟨τ, hτ⟩
  obtain ⟨z, hz⟩ := exists_sum_residueCharacters_dedekind h c hc
  refine ⟨z, z.2, ?_⟩
  let S : O := ∑ i : T, (⟨(i : G) z, z.2.2 _ (h.reps.mem i i.2)⟩ : O) * ⟨_, mem_of_v (vq i)⟩
  have hS : residue O S ≠ 0 := by
    simp only [S, map_sum, map_mul]
    convert hz using 2 with i; rw [mul_comm]; rfl
  have eS : (S : Qb) = tr T (z * u₁) / u₁ := by
    simp only [S, tr, map_mul, Finset.sum_div]
    rw [← Finset.sum_coe_sort T]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← eS]; exact (res_ne_zero S.2).1 hS

theorem tr_one (h : Unr K L O P T) : ∃ z₀ ∈ ConjugateIntegralSubmonoid K L O, tr T z₀ = 1 := by
  obtain ⟨z, hz, hv⟩ := unit_step h one_ne_zero (fun σ _ => by rw [map_one])
  rw [mul_one, div_one] at hv
  have sK := tr_mem h.reps h.gal hz.1
  have s0 : tr T z ≠ 0 := fun e => by rw [e, map_zero] at hv; exact zero_ne_one hv
  have si : (tr T z)⁻¹ ∈ O := mem_of_v (by rw [map_inv₀, hv, inv_one])
  refine ⟨z * (tr T z)⁻¹, ⟨L.mul_mem hz.1 (L.inv_mem (h.le sK)), fun σ hσ => ?_⟩, ?_⟩
  · rw [map_mul, map_inv₀, tr_fix h.reps h.gal hz.1 hσ]; exact mul_mem (hz.2 σ hσ) si
  · have : tr T (z * (tr T z)⁻¹) = tr T z * (tr T z)⁻¹ := by
      simp only [tr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [map_mul, map_inv₀]
      congr 2
      exact mem_Gal.1 (h.reps.mem τ hτ) _ sK
    rw [this, mul_inv_cancel₀ s0]

theorem avg (h : Unr K L O P T) {z₀ : Qb} (hz : z₀ ∈ ConjugateIntegralSubmonoid K L O) (h1 : tr T z₀ = 1) {x c : Qb}
    (hx : ∀ τ ∈ T, (τ x - x) / c ∈ O) : (tr T (z₀ * x) - x) / c ∈ O := by
  have e : (tr T (z₀ * x) - x) / c = ∑ τ ∈ T, τ z₀ * ((τ x - x) / c) := by
    rw [show tr T (z₀ * x) - x = tr T (z₀ * x) - tr T z₀ * x by rw [h1, one_mul]]
    simp only [tr, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div, map_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [e]
  exact sum_mem fun τ hτ => mul_mem (hz.2 τ (h.reps.mem τ hτ)) (hx τ hτ)

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {K L : Fld} {O : ValuationSubring Qb} {P : Ideal Zb} {T : Finset G}

def rh (σ : G) : Qb →+* Qb := σ.toRingEquiv.toRingHom
lemma rh_one_eq_id : rh 1 = RingHom.id Qb := rfl

def AllG (K : Fld) (O : ValuationSubring Qb) (W : WeierstrassCurve Qb) (C : VariableChange Qb) : Prop :=
  ∀ σ ∈ Gal K, EllipticTateModule.IsIntegralUnitDiscriminant O.valuation ((C.map (rh σ)) • W)

def InF (L : Fld) (C : VariableChange Qb) : Prop := (C.u : Qb) ∈ L ∧ C.r ∈ L ∧ C.s ∈ L ∧ C.t ∈ L

theorem cocyc {W : WeierstrassCurve Qb} {C : VariableChange Qb} (hA : AllG K O W C) {σ : G} (hσ : σ ∈ Gal K) :
    ∃ D : VariableChange Qb, O.valuation (D.u : Qb) = 1 ∧ O.valuation D.r ≤ 1 ∧ O.valuation D.s ≤ 1 ∧
      O.valuation D.t ≤ 1 ∧ σ C.u = D.u * C.u ∧ σ C.r = D.r * C.u ^ 2 + C.r ∧ σ C.s = C.u * D.s + C.s ∧
      σ C.t = D.t * C.u ^ 3 + D.r * C.s * C.u ^ 2 + C.t := by
  have h1 : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation (C • W) := by
    have := hA 1 (one_mem _); rwa [rh_one_eq_id, VariableChange.map_id] at this
  have e : (C.map (rh σ) * C⁻¹) * C = C.map (rh σ) := inv_mul_cancel_right _ _
  obtain ⟨a, b, c, d⟩ := vc_int O.valuation h1 (C := C.map (rh σ) * C⁻¹) (by rw [← mul_smul, e]; exact hA σ hσ)
  refine ⟨C.map (rh σ) * C⁻¹, a, b, c, d, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun X : VariableChange Qb => (X.u : Qb)) e.symm; exact this
  · have := congrArg (fun X : VariableChange Qb => X.r) e.symm; exact this
  · have := congrArg (fun X : VariableChange Qb => X.s) e.symm; exact this
  · have := congrArg (fun X : VariableChange Qb => X.t) e.symm; exact this

theorem adj {W : WeierstrassCurve Qb} {C E : VariableChange Qb} (hA : AllG K O W C)
    (hE : ∀ σ ∈ Gal K, O.valuation (σ E.u) = 1 ∧ O.valuation (σ E.r) ≤ 1 ∧ O.valuation (σ E.s) ≤ 1 ∧
      O.valuation (σ E.t) ≤ 1) : AllG K O W (E * C) := fun σ hσ => by
  obtain ⟨a, b, c, d⟩ := hE σ hσ
  have : (E * C).map (rh σ) = E.map (rh σ) * C.map (rh σ) := map_mul (VariableChange.mapHom (rh σ)) E C
  rw [this, mul_smul]
  exact integralModel_smul_variableChange O.valuation (hA σ hσ) a b c d

lemma vO {x : Qb} : x ∈ O ↔ O.valuation x ≤ 1 := (O.valuation_le_one_iff x).symm

theorem descent (h : Unr K L O P T) {W : WeierstrassCurve Qb} {C₁ : VariableChange Qb} (hL : InF L C₁)
    (hA : AllG K O W C₁) : ∃ C, InF K C ∧ EllipticTateModule.IsIntegralUnitDiscriminant O.valuation (C • W) := by
  obtain ⟨z₀, hz₀, h1⟩ := tr_one h
  have KL := h.le
  have u₁0 : (C₁.u : Qb) ≠ 0 := C₁.u.ne_zero
  have hv : ∀ σ ∈ Gal K, O.valuation (σ C₁.u) = O.valuation C₁.u := fun σ hσ => by
    obtain ⟨D, a, -, -, -, e, -⟩ := cocyc hA hσ
    rw [e, map_mul, a, one_mul]
  obtain ⟨z, hz, hzv⟩ := unit_step h u₁0 hv
  obtain ⟨u, hu⟩ : ∃ u, u = tr T (z * C₁.u) := ⟨_, rfl⟩
  rw [← hu] at hzv
  have uK : u ∈ K := hu ▸ tr_mem h.reps h.gal (L.mul_mem hz.1 hL.1)
  have u0 : u ≠ 0 := fun e => by rw [e, zero_div, map_zero] at hzv; exact zero_ne_one hzv
  have fu : ∀ σ ∈ Gal K, σ u = u := fun σ hσ => mem_Gal.1 hσ u uK
  let E₁ : VariableChange Qb := ⟨mk0' (u / C₁.u), 0, 0, 0⟩
  have hE₁u : (E₁.u : Qb) = u / C₁.u := mk0'_val (div_ne_zero u0 u₁0)
  have A₂ : AllG K O W (E₁ * C₁) := adj hA fun σ hσ => by
    refine ⟨?_, by simp [E₁], by simp [E₁], by simp [E₁]⟩
    rw [hE₁u, map_div₀, fu σ hσ, map_div₀, hv σ hσ, ← map_div₀, hzv]
  set C₂ := E₁ * C₁ with hC₂
  have C₂u : (C₂.u : Qb) = u := by
    show (E₁.u : Qb) * C₁.u = u; rw [hE₁u, div_mul_cancel₀ _ u₁0]
  have C₂r : C₂.r = C₁.r := by show 0 * (C₁.u : Qb) ^ 2 + C₁.r = C₁.r; ring
  have C₂s : C₂.s = C₁.s := by show (C₁.u : Qb) * 0 + C₁.s = C₁.s; ring
  have C₂t : C₂.t = C₁.t := by show 0 * (C₁.u : Qb) ^ 3 + 0 * C₁.s * (C₁.u : Qb) ^ 2 + C₁.t = C₁.t; ring
  have stS : ∀ σ ∈ Gal K, (σ C₂.s - C₂.s) / u ∈ O := fun σ hσ => by
    obtain ⟨D, -, -, c, -, -, -, es, -⟩ := cocyc A₂ hσ
    rw [es, C₂u, show (u * D.s + C₂.s - C₂.s) / u = D.s by field_simp; ring]; exact vO.2 c
  obtain ⟨s, hs⟩ : ∃ s, s = tr T (z₀ * C₂.s) := ⟨_, rfl⟩
  have sK : s ∈ K := hs ▸ tr_mem h.reps h.gal (L.mul_mem hz₀.1 (C₂s ▸ hL.2.2.1))
  have hsO : (s - C₂.s) / u ∈ O := hs ▸ avg h hz₀ h1 fun τ hτ => stS τ (h.reps.mem τ hτ)
  let E₂ : VariableChange Qb := ⟨1, 0, (s - C₂.s) / u, 0⟩
  have A₃ : AllG K O W (E₂ * C₂) := adj A₂ fun σ hσ => by
    refine ⟨by simp [E₂], by simp [E₂], ?_, by simp [E₂]⟩
    show O.valuation (σ ((s - C₂.s) / u)) ≤ 1
    have : σ ((s - C₂.s) / u) = (s - C₂.s) / u - (σ C₂.s - C₂.s) / u := by
      rw [map_div₀, map_sub, mem_Gal.1 hσ s sK, fu σ hσ]; ring
    rw [this]; exact vO.1 (sub_mem hsO (stS σ hσ))
  set C₃ := E₂ * C₂ with hC₃
  have C₃u : (C₃.u : Qb) = u := by show 1 * (C₂.u : Qb) = u; rw [one_mul, C₂u]
  have C₃r : C₃.r = C₂.r := by show 0 * (C₂.u : Qb) ^ 2 + C₂.r = C₂.r; ring
  have C₃s : C₃.s = s := by
    show (C₂.u : Qb) * ((s - C₂.s) / u) + C₂.s = s; rw [C₂u]; field_simp; ring
  have C₃t : C₃.t = C₂.t := by
    show 0 * (C₂.u : Qb) ^ 3 + 0 * C₂.s * (C₂.u : Qb) ^ 2 + C₂.t = C₂.t; ring
  have stR : ∀ σ ∈ Gal K, (σ C₃.r - C₃.r) / u ^ 2 ∈ O := fun σ hσ => by
    obtain ⟨D, -, b, -, -, -, er, -, -⟩ := cocyc A₃ hσ
    rw [er, C₃u, show (D.r * u ^ 2 + C₃.r - C₃.r) / u ^ 2 = D.r by field_simp; ring]; exact vO.2 b
  obtain ⟨r, hr⟩ : ∃ r, r = tr T (z₀ * C₃.r) := ⟨_, rfl⟩
  have rK : r ∈ K := hr ▸ tr_mem h.reps h.gal (L.mul_mem hz₀.1 (by rw [C₃r, C₂r]; exact hL.2.1))
  have hrO : (r - C₃.r) / u ^ 2 ∈ O := hr ▸ avg h hz₀ h1 fun τ hτ => stR τ (h.reps.mem τ hτ)
  let E₃ : VariableChange Qb := ⟨1, (r - C₃.r) / u ^ 2, 0, 0⟩
  have A₄ : AllG K O W (E₃ * C₃) := adj A₃ fun σ hσ => by
    refine ⟨by simp [E₃], ?_, by simp [E₃], by simp [E₃]⟩
    show O.valuation (σ ((r - C₃.r) / u ^ 2)) ≤ 1
    have : σ ((r - C₃.r) / u ^ 2) = (r - C₃.r) / u ^ 2 - (σ C₃.r - C₃.r) / u ^ 2 := by
      rw [map_div₀, map_sub, map_pow, mem_Gal.1 hσ r rK, fu σ hσ]; ring
    rw [this]; exact vO.1 (sub_mem hrO (stR σ hσ))
  set C₄ := E₃ * C₃ with hC₄
  have C₄u : (C₄.u : Qb) = u := by show 1 * (C₃.u : Qb) = u; rw [one_mul, C₃u]
  have C₄r : C₄.r = r := by
    show (r - C₃.r) / u ^ 2 * (C₃.u : Qb) ^ 2 + C₃.r = r; rw [C₃u]; field_simp; ring
  have C₄s : C₄.s = s := by show (C₃.u : Qb) * 0 + C₃.s = s; rw [C₃s]; ring
  have C₄t : C₄.t = (r - C₃.r) / u ^ 2 * C₃.s * (C₃.u : Qb) ^ 2 + C₃.t := by
    show 0 * (C₃.u : Qb) ^ 3 + (r - C₃.r) / u ^ 2 * C₃.s * (C₃.u : Qb) ^ 2 + C₃.t = _; ring
  have t₄L : C₄.t ∈ L := by
    rw [C₄t, C₃s, C₃u, C₃t, C₂t]
    refine L.add_mem (L.mul_mem (L.mul_mem (L.div_mem (L.sub_mem (KL rK) ?_) (pow_mem (KL uK) 2)) (KL sK))
      (pow_mem (KL uK) 2)) hL.2.2.2
    rw [C₃r, C₂r]; exact hL.2.1
  have stT : ∀ σ ∈ Gal K, (σ C₄.t - C₄.t) / u ^ 3 ∈ O := fun σ hσ => by
    obtain ⟨D, -, -, -, d, -, er, -, et⟩ := cocyc A₄ hσ
    have Dr : D.r = 0 := by
      rw [C₄r, mem_Gal.1 hσ r rK, C₄u] at er
      have : D.r * u ^ 2 = 0 := by linear_combination -er
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 u0)
    rw [et, C₄u, Dr, show (D.t * u ^ 3 + 0 * C₄.s * u ^ 2 + C₄.t - C₄.t) / u ^ 3 = D.t by field_simp; ring]
    exact vO.2 d
  obtain ⟨t, ht⟩ : ∃ t, t = tr T (z₀ * C₄.t) := ⟨_, rfl⟩
  have tK : t ∈ K := ht ▸ tr_mem h.reps h.gal (L.mul_mem hz₀.1 t₄L)
  have htO : (t - C₄.t) / u ^ 3 ∈ O := ht ▸ avg h hz₀ h1 fun τ hτ => stT τ (h.reps.mem τ hτ)
  let E₄ : VariableChange Qb := ⟨1, 0, 0, (t - C₄.t) / u ^ 3⟩
  have A₅ : AllG K O W (E₄ * C₄) := adj A₄ fun σ hσ => by
    refine ⟨by simp [E₄], by simp [E₄], by simp [E₄], ?_⟩
    show O.valuation (σ ((t - C₄.t) / u ^ 3)) ≤ 1
    have : σ ((t - C₄.t) / u ^ 3) = (t - C₄.t) / u ^ 3 - (σ C₄.t - C₄.t) / u ^ 3 := by
      rw [map_div₀, map_sub, map_pow, mem_Gal.1 hσ t tK, fu σ hσ]; ring
    rw [this]; exact vO.1 (sub_mem htO (stT σ hσ))
  refine ⟨E₄ * C₄, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show 1 * (C₄.u : Qb) ∈ K; rw [one_mul, C₄u]; exact uK
  · show 0 * (C₄.u : Qb) ^ 2 + C₄.r ∈ K; rw [C₄r, zero_mul, zero_add]; exact rK
  · show (C₄.u : Qb) * 0 + C₄.s ∈ K; rw [C₄s, mul_zero, zero_add]; exact sK
  · show (t - C₄.t) / u ^ 3 * (C₄.u : Qb) ^ 3 + 0 * C₄.s * (C₄.u : Qb) ^ 2 + C₄.t ∈ K
    rw [C₄u, show (t - C₄.t) / u ^ 3 * u ^ 3 + 0 * C₄.s * u ^ 2 + C₄.t = t by field_simp; ring]; exact tK
  · have := A₅ 1 (one_mem _); rwa [rh_one_eq_id, VariableChange.map_id] at this

end TotallyRealModularity.PadicAlgClValuationRing
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
theorem reductionTheory_holds : EllipticTateModule.T.ReductionIsHom := EllipticTateModule.t_red EllipticTateModule.fg
theorem xn1 : EllipticTateModule.T.N1 := EllipticTateModule.n1 EllipticTateModule.pointMap_additivity_holds EllipticTateModule.fg reductionTheory_holds EllipticTateModule.kernelBound_places_statement_holds (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc reductionTheory_holds)
theorem tateModuleExistence_holds₂ : EllipticTateModule.T.TateModuleExistence := EllipticTateModule.existenceProperty EllipticTateModule.pointMap_additivity_holds xn1 EllipticTateModule.ta
end TotallyRealModularity.PadicAlgClValuationRing
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {F : Type} [Field F] [CharZero F]

lemma dbl {W : WeierstrassCurve F} {x y : F} {h : W.toAffine.Nonsingular x y} {Q : W.toAffine.Point}
    (hQ : (Point.some x y h) + (Point.some x y h) = Q) (hQ0 : Q ≠ 0) :
    2 * y + W.a₁ * x + W.a₃ ≠ 0 ∧ ∃ h' : W.toAffine.Nonsingular (ex W x y)
      (-(sl W x y * (ex W x y - x) + y) - W.a₁ * ex W x y - W.a₃), Q = Point.some _ _ h' := by
  have hy : y ≠ W.toAffine.negY x y := fun e => hQ0 (by rw [← hQ]; exact Point.add_self_of_Y_eq e)
  have hD : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := fun e => hy (by rw [negY]; linear_combination e)
  refine ⟨hD, ?_⟩
  rw [Point.add_self_of_Y_ne hy] at hQ
  have hs : W.toAffine.slope x x y y = sl W x y := by
    rw [slope_of_Y_ne rfl hy, sl]; congr 1; rw [negY]; ring
  subst hQ
  have e1 : W.toAffine.addX x x (W.toAffine.slope x x y y) = ex W x y := by rw [hs, addX, ex]; ring
  have e2 : W.toAffine.addY x x y (W.toAffine.slope x x y y) =
      -(sl W x y * (ex W x y - x) + y) - W.a₁ * ex W x y - W.a₃ := by
    rw [addY, negAddY, e1, hs, negY]
  refine ⟨by rw [← e2, ← e1]; exact nonsingular_add h h fun hxy => hy hxy.2, ?_⟩
  congr 1 <;> assumption

theorem orderFour_of_double {W : WeierstrassCurve F} {x y : F} {h : W.toAffine.Nonsingular x y} {Q : W.toAffine.Point}
    (hTQ : (Point.some x y h) + (Point.some x y h) = Q) (hQ : Q + Q = 0) (hQ0 : Q ≠ 0) : D4 W x y := by
  obtain ⟨hD, h', rfl⟩ := dbl hTQ hQ0
  have hy : -(sl W x y * (ex W x y - x) + y) - W.a₁ * ex W x y - W.a₃ =
      W.toAffine.negY (ex W x y) (-(sl W x y * (ex W x y - x) + y) - W.a₁ * ex W x y - W.a₃) := by
    by_contra hne; rw [Point.add_self_of_Y_ne hne] at hQ; exact Point.some_ne_zero _ hQ
  refine ⟨?_, hD, ?_⟩
  · have := (equation_iff _ _).1 h.1; linear_combination this
  · rw [negY] at hy; linear_combination -hy

theorem orderThree_of_three_nsmul {W : WeierstrassCurve F} {x y : F} {h : W.toAffine.Nonsingular x y}
    (h3 : (3 : ℕ) • (Point.some x y h : W.toAffine.Point) = 0) : Q3 W x y := by
  have e : (Point.some x y h) + (Point.some x y h) = -(Point.some x y h : W.toAffine.Point) := by
    rw [eq_neg_iff_add_eq_zero, ← h3]; simp [succ_nsmul]
  obtain ⟨hD, h', e'⟩ := dbl e (by rw [neg_ne_zero]; exact Point.some_ne_zero _)
  rw [Point.neg_some] at e'
  have := (Point.some.inj e').1
  exact ⟨by have := (equation_iff _ _).1 h.1; linear_combination this, hD, this.symm⟩

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing

section map
variable {F : Type} [Field F] [CharZero F] (φ : F →+* F) {W : WeierstrassCurve F} (hW : W.map φ = W)
include hW

lemma fix_a : φ W.a₁ = W.a₁ ∧ φ W.a₂ = W.a₂ ∧ φ W.a₃ = W.a₃ ∧ φ W.a₄ = W.a₄ ∧ φ W.a₆ = W.a₆ :=
  ⟨congrArg a₁ hW, congrArg a₂ hW, congrArg a₃ hW, congrArg a₄ hW, congrArg a₆ hW⟩

lemma sl_map (x y : F) : φ (sl W x y) = sl W (φ x) (φ y) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := fix_a φ hW
  simp only [sl, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, h1, h2, h3, h4]

lemma ex_map (x y : F) : φ (ex W x y) = ex W (φ x) (φ y) := by
  obtain ⟨h1, h2, -, -, -⟩ := fix_a φ hW
  simp only [ex, map_sub, map_add, map_mul, map_pow, map_ofNat, h1, h2, sl_map φ hW]

lemma orderFour_map {x y : F} (d : D4 W x y) : D4 W (φ x) (φ y) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := fix_a φ hW
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg φ d.eq
    simpa only [map_add, map_mul, map_pow, h1, h2, h3, h4, h6] using this
  · intro e; apply d.ne; apply φ.injective
    simpa only [map_add, map_mul, map_ofNat, map_zero, h1, h3] using e
  · have := congrArg φ d.two
    simpa only [map_add, map_mul, map_sub, map_ofNat, map_zero, h1, h3, sl_map φ hW, ex_map φ hW] using this

lemma orderThree_map {x y : F} (d : Q3 W x y) : Q3 W (φ x) (φ y) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := fix_a φ hW
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg φ d.eq
    simpa only [map_add, map_mul, map_pow, h1, h2, h3, h4, h6] using this
  · intro e; apply d.ne; apply φ.injective
    simpa only [map_add, map_mul, map_ofNat, map_zero, h1, h3] using e
  · rw [← ex_map φ hW, d.ex]

lemma mk0'_map (z : F) : Units.map (φ : F →* F) (mk0' z) = mk0' (φ z) := by
  by_cases h : z = 0
  · subst h; simp [mk0']
  · have : φ z ≠ 0 := (map_ne_zero φ).2 h
    ext; simp [mk0', h, this]

lemma C4_map (x y : F) : (C4 W x y).map φ = C4 W (φ x) (φ y) := by
  obtain ⟨h1, -, h3, -, -⟩ := fix_a φ hW
  have := mk0'_map φ hW (sl W x y + W.a₁ / 2)
  simp only [map_add, map_div₀, map_ofNat, h1, sl_map φ hW] at this
  ext <;> simp [C4, this, map_div₀, map_ofNat, h1, h3, ex_map φ hW]

lemma C3_map (x₀ y₀ x₁ : F) : (C3 W x₀ y₀ x₁).map φ = C3 W (φ x₀) (φ y₀) (φ x₁) := by
  obtain ⟨h1, -, h3, -, -⟩ := fix_a φ hW
  have := mk0'_map φ hW ((2 * y₀ + W.a₁ * x₀ + W.a₃) / (x₁ - x₀))
  simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, h1, h3] at this
  ext <;> simp [C3, this, sl_map φ hW]

end map

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing

lemma coords_mem_torsionField (k : Fld) (W : WeierstrassCurve Qb) (n : ℕ) {x y : Qb} {h : W.toAffine.Nonsingular x y}
    (hn : n • (Point.some x y h : EllipticTateModule.Pt W) = 0) : x ∈ EllipticTateModule.tf k W n ∧ y ∈ EllipticTateModule.tf k W n :=
  ⟨le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hn, Or.inl rfl⟩),
   le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hn, Or.inr rfl⟩)⟩

lemma ex_ne (W : WeierstrassCurve Qb) (hΔ : W.Δ ≠ 0) (n : ℕ) (hn : 1 < n) :
    ∃ Q : EllipticTateModule.Pt W, n • Q = 0 ∧ Q ≠ 0 := by
  obtain ⟨-, fin, card⟩ := xn1 Qb W n hΔ (by omega)
  have c := card (by exact_mod_cast (by omega : n ≠ 0))
  by_contra H; push Not at H
  have : Subsingleton {P : EllipticTateModule.Pt W // n • P = 0} := ⟨fun a b => Subtype.ext (by rw [H a.1 a.2, H b.1 b.2])⟩
  have := Finite.card_le_one_iff_subsingleton.2 this
  rw [c] at this
  have : 1 < n ^ 2 := one_lt_pow₀ hn two_ne_zero
  omega

theorem torsion_exists_point_order_four (W : WeierstrassCurve Qb) (hΔ : W.Δ ≠ 0) :
    ∃ x y, D4 W x y ∧ ∃ h : W.toAffine.Nonsingular x y, (4 : ℕ) • (Point.some x y h : EllipticTateModule.Pt W) = 0 := by
  obtain ⟨Q, hQ, hQ0⟩ := ex_ne W hΔ 2 one_lt_two
  obtain ⟨div, -, -⟩ := xn1 Qb W 2 hΔ two_ne_zero
  obtain ⟨T, hT⟩ := div Q
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd (hT.symm.trans (smul_zero 2)) hQ0
  · refine ⟨x, y, orderFour_of_double (by rw [← two_nsmul]; exact hT) (by rw [← two_nsmul]; exact hQ) hQ0, h, ?_⟩
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul, hT, hQ]

theorem torsion_exists_points_order_three (W : WeierstrassCurve Qb) (hΔ : W.Δ ≠ 0) : ∃ x₀ y₀ x₁ y₁, Q3 W x₀ y₀ ∧ Q3 W x₁ y₁ ∧ x₁ ≠ x₀ ∧
    (∃ h : W.toAffine.Nonsingular x₀ y₀, (3 : ℕ) • (Point.some x₀ y₀ h : EllipticTateModule.Pt W) = 0) ∧
    (∃ h : W.toAffine.Nonsingular x₁ y₁, (3 : ℕ) • (Point.some x₁ y₁ h : EllipticTateModule.Pt W) = 0) := by
  obtain ⟨T, hT, hT0⟩ := ex_ne W hΔ 3 (by norm_num)
  obtain ⟨-, fin, card⟩ := xn1 Qb W 3 hΔ (by norm_num)
  have c : Nat.card {P : EllipticTateModule.Pt W // 3 • P = 0} = 9 := by simpa using card (by norm_num)
  obtain ⟨Q, hQ, hQs⟩ : ∃ Q : EllipticTateModule.Pt W, 3 • Q = 0 ∧ Q ∉ ({0, T, -T} : Finset (EllipticTateModule.Pt W)) := by
    by_contra H; push Not at H
    have := Nat.card_le_card_of_injective (fun P : {P : EllipticTateModule.Pt W // 3 • P = 0} =>
      (⟨P.1, H P.1 P.2⟩ : ({0, T, -T} : Finset (EllipticTateModule.Pt W)))) (fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e))
    rw [c, Nat.card_eq_fintype_card, Fintype.card_coe] at this
    have := Finset.card_le_three (a := (0 : EllipticTateModule.Pt W)) (b := T) (c := -T)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQs
  obtain ⟨hQ0, hQT, hQT'⟩ := hQs
  rcases T with _ | ⟨x₀, y₀, h₀⟩
  · exact absurd rfl hT0
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hQ0
  refine ⟨x₀, y₀, x₁, y₁, orderThree_of_three_nsmul hT, orderThree_of_three_nsmul hQ, fun e => ?_, ⟨h₀, hT⟩, ⟨h₁, hQ⟩⟩
  rcases Y_eq_of_X_eq h₁.1 h₀.1 e with e' | e'
  · subst e e'; exact hQT rfl
  · subst e e'; exact hQT' (by rw [Point.neg_some])

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
end
