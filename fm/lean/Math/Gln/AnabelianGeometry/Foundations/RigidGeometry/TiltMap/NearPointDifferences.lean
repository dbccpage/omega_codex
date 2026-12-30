import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.ParameterDenominator
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
section U0P
variable {S S' : Type} [NormedField S] [NormedField S'] [IsUltrametricDist S] [IsUltrametricDist S']
  {s : S → S'} {ρ η θ : ℝ}

theorem norm_y_le_one_of_legendre_equation {L : Type} [NormedField L] [IsUltrametricDist L] {la x y : L} (hl : ‖la‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hxy : y ^ 2 = x * (x - 1) * (x - la)) : ‖y‖ ≤ 1 := by
  have hx1 : ‖x - 1‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hx (by rw [norm_one]))
  have hxl : ‖x - la‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hx hl)
  have : ‖y‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hxy, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ hx (norm_nonneg _) hx1) (norm_nonneg _) hxl
  nlinarith [norm_nonneg y]

theorem norm_le_one_of_near_isometric_image (hsn : ∀ z, ‖s z‖ = ‖z‖) (hη1 : η < 1) {x : S} {X : S'} (hx : ‖x‖ ≤ 1) (e : ‖X - s x‖ ≤ η) :
    ‖X‖ ≤ 1 := by
  have : X = (X - s x) + s x := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e.trans hη1.le) (by rw [hsn]; exact hx))

theorem norm_eq_one_of_near_isometric_image (hsn : ∀ z, ‖s z‖ = ‖z‖) (hη1 : η < 1) {x : S} {X : S'} (hx : ‖x‖ = 1) (e : ‖X - s x‖ ≤ η) :
    ‖X‖ = 1 := by
  have : X = s x + (X - s x) := by ring
  rw [this, norm_add_eq_left_of_norm_lt₄ (by rw [hsn, hx]; exact lt_of_le_of_lt e hη1), hsn, hx]

theorem pointParameter_zero {L : Type} [Field L] {la : L} : tc (0 : Pt la) = 0 := by
  unfold tc; rw [dif_neg]; rintro ⟨q, h, e⟩; cases e

theorem norm_parameter_sub_map_le_of_slope (hs : IsApproximateHom s ρ) (hsn : ∀ z, ‖s z‖ = ‖z‖) (hρ0 : 0 ≤ ρ) (hη : ρ ≤ η) (hη1 : η < 1) (hθ1 : θ < 1)
    {la : S} {laB : S'} (hl : ‖la‖ ≤ 1) (hlB : ‖laB - s la‖ ≤ η)
    {x y x0 y0 : S} (h : (LegendreAffineCurve la).Nonsingular x y) (h0 : (LegendreAffineCurve la).Nonsingular x0 y0) (hx : ‖x‖ ≤ 1) (hx0 : ‖x0‖ ≤ 1)
    {X Y X0 Y0 : S'} (H : (LegendreAffineCurve laB).Nonsingular X Y) (H0 : (LegendreAffineCurve laB).Nonsingular X0 Y0)
    (eX : ‖X - s x‖ ≤ η) (eY : ‖Y - s y‖ ≤ η) (eX0 : ‖X0 - s x0‖ ≤ η)
    {Num Den : S} {NumB DenB : S'} (hDen : ‖Den‖ = 1) (hNum : ‖Num‖ ≤ θ)
    (rel : ¬(x = x0 ∧ y = y0) → (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) * Num = Den)
    (relB : ¬(X = X0 ∧ Y = Y0) → (LegendreAffineCurve laB).slope X X0 Y ((LegendreAffineCurve laB).negY X0 Y0) * NumB = DenB)
    (eNum : ‖NumB - s Num‖ ≤ η) (eDen : ‖DenB - s Den‖ ≤ η)
    (deg : (x = x0 ∧ y = y0) → Num = 0) (degB : (X = X0 ∧ Y = Y0) → NumB = 0) :
    ‖tc (Point.some X Y H - Point.some X0 Y0 H0 : Pt laB) - s (tc (Point.some x y h - Point.some x0 y0 h0 : Pt la))‖ ≤ η := by
  have hρ1 : ρ ≤ 1 := hη.trans hη1.le
  have hy := norm_y_le_one_of_legendre_equation hl hx (LtL_E2_E.legendre_equation_of_nonsingular₂ h)
  have hlB1 : ‖laB‖ ≤ 1 := norm_le_one_of_near_isometric_image hsn hη1 hl hlB
  have hY := norm_y_le_one_of_legendre_equation hlB1 (norm_le_one_of_near_isometric_image hsn hη1 hx eX) (LtL_E2_E.legendre_equation_of_nonsingular₂ H)
  have hX := norm_le_one_of_near_isometric_image hsn hη1 hx eX
  have hDenB : ‖DenB‖ = 1 := norm_eq_one_of_near_isometric_image hsn hη1 hDen eDen
  have hDen0 : Den ≠ 0 := by rintro rfl; simp at hDen
  have hdenomNeZero : DenB ≠ 0 := by rintro rfl; simp at hDenB
  have hNum1 : ‖Num‖ ≤ 1 := hNum.trans hθ1.le
  have hnumNormLeOne : ‖NumB‖ ≤ 1 := norm_le_one_of_near_isometric_image hsn hη1 hNum1 eNum
  set t := Num * Den⁻¹ with htd
  set tB := NumB * DenB⁻¹ with htBd
  have ht : ‖t‖ ≤ θ := by rw [htd, norm_mul, norm_inv, hDen, inv_one, mul_one]; exact hNum
  have ht1 : ‖t‖ < 1 := lt_of_le_of_lt ht hθ1
  have hDi : ‖Den⁻¹‖ ≤ 1 := by rw [norm_inv, hDen, inv_one]
  have etB : ‖tB - s t‖ ≤ η := approximateHom_near_mul hs hη hρ1 hNum1 hDi hnumNormLeOne eNum (approximateHom_near_inv hs hρ0 hη hρ1 hDen hDenB eDen)
  have htB1 : ‖tB‖ < 1 := by
    have : tB = (tB - s t) + s t := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt etB hη1) (by rw [hsn]; exact ht1))
  set c := 1 + la - x - x0 with hcd
  set cB := 1 + laB - X - X0 with hcBd
  have h1 : ‖(1 : S)‖ ≤ 1 := by rw [norm_one]
  have h1l : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hl)
  have h1lx : ‖1 + la - x‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le h1l hx)
  have hc : ‖c‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le h1lx hx0)
  have hcx : ‖c - x‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hc hx)
  have ec : ‖cB - s c‖ ≤ η := approximateHom_near_sub hs hρ0 hη h1lx hx0 (approximateHom_near_sub hs hρ0 hη h1l hx
    (approximateHom_near_add hs hη h1 hl (approximateHom_near_one hs hη) hlB) eX) eX0
  have hcB : ‖cB‖ ≤ 1 := norm_le_one_of_near_isometric_image hsn hη1 hc ec
  have hcxB : ‖cB - X‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hcB hX)
  obtain ⟨hDn, hQ⟩ := norm_parameter_denominator_eq_one hc hcx hy ht1
  obtain ⟨hDnB, hQB⟩ := norm_parameter_denominator_eq_one hcB hcxB hY htB1
  have hDn0 : 1 + (c - x) * t ^ 2 + y * t ^ 3 ≠ 0 := by intro h'; rw [h', norm_zero] at hDn; exact zero_ne_one hDn
  have hcubicDenNeZero : 1 + (cB - X) * tB ^ 2 + Y * tB ^ 3 ≠ 0 := by intro h'; rw [h', norm_zero] at hDnB; exact zero_ne_one hDnB
  have kt : ¬(x = x0 ∧ y = y0) → t * (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) = 1 := fun hp => by
    rw [htd, mul_comm Num, mul_assoc, mul_comm Num, rel hp, inv_mul_cancel₀ hDen0]
  have ktB : ¬(X = X0 ∧ Y = Y0) → tB * (LegendreAffineCurve laB).slope X X0 Y ((LegendreAffineCurve laB).negY X0 Y0) = 1 := fun hp => by
    rw [htBd, mul_comm NumB, mul_assoc, mul_comm NumB, relB hp, inv_mul_cancel₀ hdenomNeZero]
  have hs0 : s 0 = 0 := norm_eq_zero.1 (by rw [hsn, norm_zero])
  by_cases hp : x = x0 ∧ y = y0 <;> by_cases hP : X = X0 ∧ Y = Y0
  · obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hP
    rw [sub_self, sub_self, pointParameter_zero, pointParameter_zero, hs0, sub_zero, norm_zero]
    exact hρ0.trans hη
  · have e := pointParameter_sub_eq_inverse_slope H H0 hP (ktB hP) hcubicDenNeZero
    obtain ⟨rfl, rfl⟩ := hp
    rw [sub_self, pointParameter_zero, hs0, sub_zero, e]
    have hN0 : Num = 0 := deg ⟨rfl, rfl⟩
    have : t = 0 := by rw [htd, hN0, zero_mul]
    rw [this, hs0, sub_zero] at etB
    exact hQB.trans etB
  · have e := pointParameter_sub_eq_inverse_slope h h0 hp (kt hp) hDn0
    obtain ⟨rfl, rfl⟩ := hP
    rw [sub_self, pointParameter_zero, e, zero_sub, norm_neg, hsn]
    have hNB0 : NumB = 0 := degB ⟨rfl, rfl⟩
    rw [hNB0, zero_sub, norm_neg, hsn] at eNum
    refine hQ.trans ?_
    rw [htd, norm_mul, norm_inv, hDen, inv_one, mul_one]; exact eNum
  · rw [pointParameter_sub_eq_inverse_slope h h0 hp (kt hp) hDn0, pointParameter_sub_eq_inverse_slope H H0 hP (ktB hP) hcubicDenNeZero]
    exact approximateHom_near_parameter_formula hs hρ0 hη hη1 ht1 hc hx hy htB1 hcB hX hY etB ec eX eY

theorem norm_parameter_sub_map_parameter_le (hs : IsApproximateHom s ρ) (hsn : ∀ z, ‖s z‖ = ‖z‖) (hρ0 : 0 ≤ ρ) (hη : ρ ≤ η) (hη1 : η < 1) (hθ1 : θ < 1)
    {la : S} {laB : S'} (h2 : ‖(2 : S)‖ = 1) (hl : ‖la‖ = 1) (hl1 : ‖la - 1‖ = 1) (hlB : ‖laB - s la‖ ≤ η)
    {x y x0 y0 : S} (h : (LegendreAffineCurve la).Nonsingular x y) (h0 : (LegendreAffineCurve la).Nonsingular x0 y0) (hx : ‖x‖ ≤ 1) (hx0 : ‖x0‖ ≤ 1)
    (hdx : ‖x - x0‖ ≤ θ) (hdy : ‖y - y0‖ ≤ θ)
    {X Y X0 Y0 : S'} (H : (LegendreAffineCurve laB).Nonsingular X Y) (H0 : (LegendreAffineCurve laB).Nonsingular X0 Y0)
    (eX : ‖X - s x‖ ≤ η) (eY : ‖Y - s y‖ ≤ η) (eX0 : ‖X0 - s x0‖ ≤ η) (eY0 : ‖Y0 - s y0‖ ≤ η) :
    ‖tc (Point.some X Y H - Point.some X0 Y0 H0 : Pt laB) - s (tc (Point.some x y h - Point.some x0 y0 h0 : Pt la))‖ ≤ η := by
  have hρ1 : ρ ≤ 1 := hη.trans hη1.le
  have hy := norm_y_le_one_of_legendre_equation hl.le hx (LtL_E2_E.legendre_equation_of_nonsingular₂ h)
  have hy0 := norm_y_le_one_of_legendre_equation hl.le hx0 (LtL_E2_E.legendre_equation_of_nonsingular₂ h0)
  have h1 : ‖(1 : S)‖ ≤ 1 := by rw [norm_one]
  have hθ0 : 0 ≤ θ := le_trans (norm_nonneg _) hdx
  rcases legendre_reduction_smooth h2 hl hl1 hx (LtL_E2_E.legendre_equation_of_nonsingular₂ h) with hA | hA
  · have hN : ‖y + y0‖ = 1 := by
      have e : y + y0 = 2 * y + (y0 - y) := by ring
      rw [e, norm_add_eq_left_of_norm_lt₄ (by rw [hA, norm_sub_rev]; exact lt_of_le_of_lt hdy hθ1), hA]
    refine norm_parameter_sub_map_le_of_slope hs hsn hρ0 hη hη1 hθ1 hl.le hlB h h0 hx hx0 H H0 eX eY eX0 (Num := x - x0) (Den := y + y0)
      (NumB := X - X0) (DenB := Y + Y0) hN hdx (fun hp => (legendre_slope_mul_coord_sub h h0 hp).1) (fun hp => (legendre_slope_mul_coord_sub H H0 hp).1)
      (approximateHom_near_sub hs hρ0 hη hx hx0 eX eX0) (approximateHom_near_add hs hη hy hy0 eY eY0) (fun hp => by rw [hp.1, sub_self])
      (fun hp => by rw [hp.1, sub_self])
  · have hG : ‖x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0) + la‖ = 1 := by
      have e : x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0) + la =
          (3 * x ^ 2 - 2 * (1 + la) * x + la) + (x0 - x) * (x0 + 2 * x - 1 - la) := by ring
      have hW : ‖x0 + 2 * x - 1 - la‖ ≤ 1 := by
        refine (ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((ultrametric_norm_sub_le_max₄ _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le hx0 ?_)) h1)) hl.le)
        rw [norm_mul]; exact mul_le_one₀ h2.le (norm_nonneg _) hx
      rw [e, norm_add_eq_left_of_norm_lt₄, hA]
      rw [hA, norm_mul, norm_sub_rev]
      calc ‖x - x0‖ * ‖x0 + 2 * x - 1 - la‖ ≤ θ * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hθ1
    have hl1' : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hl.le)
    have hxx : ‖x + x0‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hx0)
    have hx2 : ‖x ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx)
    have hx02 : ‖x0 ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx0)
    have hxx0 : ‖x * x0‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hx0
    have hs1 : ‖x ^ 2 + x * x0‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx2 hxx0)
    have hs2 : ‖x ^ 2 + x * x0 + x0 ^ 2‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs1 hx02)
    have hlx : ‖(1 + la) * (x + x0)‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hl1' (norm_nonneg _) hxx
    have hs3 : ‖x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0)‖ ≤ 1 := (ultrametric_norm_sub_le_max₄ _ _).trans (max_le hs2 hlx)
    have hX := norm_le_one_of_near_isometric_image hsn hη1 hx eX
    have hla1B : ‖(1 + laB) - s (1 + la)‖ ≤ η := approximateHom_near_add hs hη h1 hl.le (approximateHom_near_one hs hη) hlB
    have eG : ‖(X ^ 2 + X * X0 + X0 ^ 2 - (1 + laB) * (X + X0) + laB) -
        s (x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0) + la)‖ ≤ η :=
      approximateHom_near_add hs hη hs3 hl.le (approximateHom_near_sub hs hρ0 hη hs2 hlx
        (approximateHom_near_add hs hη hs1 hx02 (approximateHom_near_add hs hη hx2 hxx0 (approximateHom_near_pow hs hη hρ1 hx hX eX 2)
          (approximateHom_near_mul hs hη hρ1 hx hx0 hX eX eX0)) (approximateHom_near_pow hs hη hρ1 hx0 (norm_le_one_of_near_isometric_image hsn hη1 hx0 eX0) eX0 2))
        (approximateHom_near_mul hs hη hρ1 hl1' hxx (norm_le_one_of_near_isometric_image hsn hη1 hl1' hla1B) hla1B (approximateHom_near_add hs hη hx hx0 eX eX0))) hlB
    refine norm_parameter_sub_map_le_of_slope hs hsn hρ0 hη hη1 hθ1 hl.le hlB h h0 hx hx0 H H0 eX eY eX0 (Num := y - y0)
      (Den := x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0) + la) (NumB := Y - Y0)
      (DenB := X ^ 2 + X * X0 + X0 ^ 2 - (1 + laB) * (X + X0) + laB) hG hdy
      (fun hp => (legendre_slope_mul_coord_sub h h0 hp).2) (fun hp => (legendre_slope_mul_coord_sub H H0 hp).2)
      (approximateHom_near_sub hs hρ0 hη hy hy0 eY eY0) eG (fun hp => by rw [hp.2, sub_self])
      (fun hp => by rw [hp.2, sub_self])
end U0P
end PadicSections.G.LocalCurveModels
