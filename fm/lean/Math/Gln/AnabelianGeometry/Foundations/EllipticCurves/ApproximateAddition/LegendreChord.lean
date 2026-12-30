import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace APCl
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem na {δ : ℝ} {x y : K} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem nn {δ : ℝ} {x : K} (hx : ‖x‖ ≤ δ) : ‖-x‖ ≤ δ := by rwa [norm_neg]
theorem ns {δ : ℝ} {x y : K} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x - y‖ ≤ δ := by
  rw [sub_eq_add_neg]; exact na hx (nn hy)
theorem nm {δ : ℝ} {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ δ) : ‖x * y‖ ≤ δ := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
theorem n1 : ‖(1 : K)‖ ≤ 1 := by simp
theorem unit_add {u v : K} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) : ‖u + v‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu]; exact (ne_of_lt hv).symm), hu]
  exact max_eq_left hv.le
theorem le_of_mul_unit {δ : ℝ} {s d : K} (hd : ‖d‖ = 1) (h : ‖s * d‖ ≤ δ) : ‖s‖ ≤ δ := by
  rwa [norm_mul, hd, mul_one] at h
def f (a x : K) : K := x ^ 3 - (1 + a) * x ^ 2 + a * x
def N (a x₁ x₂ : K) : K := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (1 + a) * (x₁ + x₂) + a
theorem eq_iff {L : Type} [Field L] (a x y : L) : (LegendreAffineCurve a).Equation x y ↔ y ^ 2 = x ^ 3 - (1 + a) * x ^ 2 + a * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [LegendreAffineCurve]
  constructor <;> intro h <;> linear_combination h
theorem nonsing {L : Type} [Field L] {a x y : L} (h2 : (2 : L) ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (h : y ^ 2 = x ^ 3 - (1 + a) * x ^ 2 + a * x) : (LegendreAffineCurve a).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(eq_iff a x y).2 h, ?_⟩
  simp only [LegendreAffineCurve]
  by_cases hy : y = 0
  · left
    subst hy
    have hx : x * (x - 1) * (x - a) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 hx with hx | hx
    · rcases mul_eq_zero.1 hx with hx | hx
      · subst hx; intro e; apply ha0; linear_combination -e
      · have : x = 1 := by linear_combination hx
        subst this; intro e; apply ha1; linear_combination e
    · have : x = a := by linear_combination hx
      rw [this]; intro e
      have : a * (a - 1) = 0 := by linear_combination -e
      rcases mul_eq_zero.1 this with h' | h'
      · exact ha0 h'
      · exact ha1 (by linear_combination h')
  · right
    intro e; apply hy
    have : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h2
theorem hensel [IsAlgClosed K] (a X Y : K) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ‖Y ^ 2 - f a X‖ ≤ ρ ^ 2) :
    ∃ y, y ^ 2 = f a X ∧ ‖y - Y‖ ≤ ρ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f a X) (by norm_num : 0 < 2)
  by_cases h1 : ‖z - Y‖ ≤ ρ
  · exact ⟨z, hz, h1⟩
  refine ⟨-z, by rw [neg_sq, hz], ?_⟩
  by_contra h2
  push Not at h1 h2
  have e : (z - Y) * (-z - Y) = Y ^ 2 - f a X := by rw [← hz]; ring
  have : ρ ^ 2 < ‖z - Y‖ * ‖-z - Y‖ := by rw [sq]; exact mul_lt_mul'' h1 h2 hρ hρ
  rw [← norm_mul, e] at this; linarith
section Sl
variable {L : Type} [Field L] [DecidableEq L]
theorem negY_eq (a x y : L) : (LegendreAffineCurve a).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
theorem addX_eq (a x₁ x₂ s : L) : (LegendreAffineCurve a).addX x₁ x₂ s = s ^ 2 + (1 + a) - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX, LegendreAffineCurve]; ring
theorem addY_eq (a x₁ x₂ y₁ s : L) : (LegendreAffineCurve a).addY x₁ x₂ y₁ s = -(s * ((LegendreAffineCurve a).addX x₁ x₂ s - x₁) + y₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, negY_eq]
theorem slope_sym {a x₁ x₂ y₁ y₂ : L} (e₁ : y₁ ^ 2 = x₁ ^ 3 - (1 + a) * x₁ ^ 2 + a * x₁)
    (e₂ : y₂ ^ 2 = x₂ ^ 3 - (1 + a) * x₂ ^ 2 + a * x₂) (hs : y₁ + y₂ ≠ 0) :
    (LegendreAffineCurve a).slope x₁ x₂ y₁ y₂ * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (1 + a) * (x₁ + x₂) + a ∧
      ¬(x₁ = x₂ ∧ y₁ = (LegendreAffineCurve a).negY x₂ y₂) := by
  refine ⟨?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₂ = y₁ := by
        have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by rw [hx] at e₁; linear_combination e₁ - e₂
        have := (mul_eq_zero.1 h0).resolve_right hs
        linear_combination -this
      have hne : y₁ ≠ (LegendreAffineCurve a).negY x₂ y₂ := by
        rw [negY_eq]; intro h; apply hs; linear_combination h
      rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hne, negY_eq, hy, ← hx]
      have hd : y₁ - -y₁ ≠ 0 := by
        intro h; apply hs; rw [hy]; linear_combination h
      rw [div_mul_eq_mul_div, div_eq_iff hd]
      simp only [LegendreAffineCurve]; ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      rw [div_mul_eq_mul_div, div_eq_iff hx']
      linear_combination e₁ - e₂
  · rintro ⟨-, h⟩; rw [negY_eq] at h; apply hs; linear_combination h
theorem slope_chord {a x₁ x₂ y₁ y₂ : L} (hx : x₁ ≠ x₂) :
    (LegendreAffineCurve a).slope x₁ x₂ y₁ y₂ * (x₂ - x₁) = y₂ - y₁ ∧ ¬(x₁ = x₂ ∧ y₁ = (LegendreAffineCurve a).negY x₂ y₂) := by
  refine ⟨?_, fun h => hx h.1⟩
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  field_simp
  ring
end Sl
theorem fin {a x₁ y₁ x₂ s Λ X₁ X₂ Y₁ X₃ Y₃ : K} {δ : ℝ} (hδ : δ < 1) (hΛ : ‖Λ‖ ≤ 1)
    (hX₁ : ‖X₁‖ ≤ 1) (hX₃ : ‖X₃‖ ≤ 1)
    (d₁ : ‖x₁ - X₁‖ ≤ δ) (d₂ : ‖x₂ - X₂‖ ≤ δ) (d₃ : ‖y₁ - Y₁‖ ≤ δ) (ds : ‖s - Λ‖ ≤ δ)
    (e₃ : ‖X₃ - (Λ ^ 2 + (1 + a) - X₁ - X₂)‖ ≤ δ) (e₄ : ‖Y₃ + (Λ * (X₃ - X₁) + Y₁)‖ ≤ δ) :
    ‖(LegendreAffineCurve a).addX x₁ x₂ s - X₃‖ ≤ δ ∧ ‖(LegendreAffineCurve a).addY x₁ x₂ y₁ s - Y₃‖ ≤ δ := by
  have h1 := hδ.le
  have iS : ‖s + Λ‖ ≤ 1 := by
    have : s + Λ = (s - Λ) + (Λ + Λ) := by ring
    rw [this]; exact na (ds.trans h1) (na hΛ hΛ)
  have hx3 : ‖(LegendreAffineCurve a).addX x₁ x₂ s - X₃‖ ≤ δ := by
    rw [addX_eq]
    have : s ^ 2 + (1 + a) - x₁ - x₂ - X₃ = (s + Λ) * (s - Λ) - (x₁ - X₁) - (x₂ - X₂) - (X₃ - (Λ ^ 2 + (1 + a) - X₁ - X₂)) := by ring
    rw [this]; exact ns (ns (ns (nm iS ds) d₁) d₂) e₃
  refine ⟨hx3, ?_⟩
  set x₃ := (LegendreAffineCurve a).addX x₁ x₂ s
  have i3 : ‖x₃‖ ≤ 1 := by
    have : x₃ = X₃ + (x₃ - X₃) := by ring
    rw [this]; exact na hX₃ (hx3.trans h1)
  have i1 : ‖x₁‖ ≤ 1 := by
    have : x₁ = X₁ + (x₁ - X₁) := by ring
    rw [this]; exact na hX₁ (d₁.trans h1)
  rw [addY_eq]
  have : -(s * (x₃ - x₁) + y₁) - Y₃ = -(Y₃ + (Λ * (X₃ - X₁) + Y₁)) - ((x₃ - x₁) * (s - Λ) + Λ * ((x₃ - X₃) - (x₁ - X₁)) + (y₁ - Y₁)) := by ring
  rw [this]
  exact ns (nn e₄) (na (na (nm (ns i3 i1) ds) (nm hΛ (ns hx3 d₁))) d₃)
theorem co_neg {a x y : K} {P : Pt a} (h : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (-P) x (-y) := by
  obtain ⟨h', rfl⟩ := h
  rw [WeierstrassCurve.Affine.Point.neg_some]
  generalize_proofs hn
  refine ⟨negY_eq a x y ▸ hn, ?_⟩
  simp only [negY_eq]
theorem hensel_pt [IsAlgClosed K] {a : K} (h2 : (2 : K) ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (X Y : K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ‖Y ^ 2 - f a X‖ ≤ ρ ^ 2) : ∃ (P : Pt a) (y : K), HasAffineCoordinates₂ P X y ∧ ‖y - Y‖ ≤ ρ := by
  obtain ⟨y, hy, hn⟩ := hensel a X Y hρ h
  exact ⟨_, y, ⟨nonsing h2 ha0 ha1 hy, rfl⟩, hn⟩
theorem core_sym {a : K} {δ : ℝ} (hδ : δ < 1) {P₁ P₂ : Pt a} {x₁ y₁ x₂ y₂ X₁ Y₁ X₂ Y₂ X₃ Y₃ Λ : K}
    (c₁ : HasAffineCoordinates₂ P₁ x₁ y₁) (c₂ : HasAffineCoordinates₂ P₂ x₂ y₂) (ha : ‖a‖ ≤ 1) (hΛ : ‖Λ‖ ≤ 1)
    (hX₁ : ‖X₁‖ ≤ 1) (hX₂ : ‖X₂‖ ≤ 1) (hX₃ : ‖X₃‖ ≤ 1)
    (d₁ : ‖x₁ - X₁‖ ≤ δ) (d₂ : ‖x₂ - X₂‖ ≤ δ) (d₃ : ‖y₁ - Y₁‖ ≤ δ) (d₄ : ‖y₂ - Y₂‖ ≤ δ)
    (hu : ‖Y₁ + Y₂‖ = 1) (hL : Λ * (Y₁ + Y₂) = N a X₁ X₂)
    (e₃ : ‖X₃ - (Λ ^ 2 + (1 + a) - X₁ - X₂)‖ ≤ δ) (e₄ : ‖Y₃ + (Λ * (X₃ - X₁) + Y₁)‖ ≤ δ) :
    ∃ x₃ y₃, HasAffineCoordinates₂ (P₁ + P₂) x₃ y₃ ∧ ‖x₃ - X₃‖ ≤ δ ∧ ‖y₃ - Y₃‖ ≤ δ := by
  obtain ⟨h₁, rfl⟩ := c₁
  obtain ⟨h₂, rfl⟩ := c₂
  have E₁ := (eq_iff a x₁ y₁).1 h₁.1
  have E₂ := (eq_iff a x₂ y₂).1 h₂.1
  have hδ1 := hδ.le
  have hy : ‖y₁ + y₂‖ = 1 := by
    have : y₁ + y₂ = (Y₁ + Y₂) + ((y₁ - Y₁) + (y₂ - Y₂)) := by ring
    rw [this]; exact unit_add hu (lt_of_le_of_lt (na d₃ d₄) hδ)
  have hs0 : y₁ + y₂ ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨hsl, hnd⟩ := slope_sym (a := a) E₁ E₂ hs0
  rw [WeierstrassCurve.Affine.Point.add_some hnd]
  refine ⟨_, _, ⟨_, rfl⟩, fin hδ hΛ hX₁ hX₃ d₁ d₂ d₃ ?_ e₃ e₄⟩
  have i1 : ‖x₁‖ ≤ 1 := by
    have : x₁ = X₁ + (x₁ - X₁) := by ring
    rw [this]; exact na hX₁ (d₁.trans hδ1)
  have i2 : ‖x₂‖ ≤ 1 := by
    have : x₂ = X₂ + (x₂ - X₂) := by ring
    rw [this]; exact na hX₂ (d₂.trans hδ1)
  have i1a : ‖1 + a‖ ≤ 1 := na n1 ha
  refine le_of_mul_unit hy ?_
  unfold N at hL
  have e : ((LegendreAffineCurve a).slope x₁ x₂ y₁ y₂ - Λ) * (y₁ + y₂) =
      (x₁ + X₁ + x₂ - (1 + a)) * (x₁ - X₁) + (x₂ + X₂ + X₁ - (1 + a)) * (x₂ - X₂) - Λ * ((y₁ - Y₁) + (y₂ - Y₂)) := by
    linear_combination hsl - hL
  rw [e]
  exact ns (na (nm (ns (na (na i1 hX₁) i2) i1a) d₁) (nm (ns (na (na i2 hX₂) hX₁) i1a) d₂)) (nm hΛ (na d₃ d₄))
theorem core_chord {a : K} {δ : ℝ} (hδ : δ < 1) {P₁ P₂ : Pt a} {x₁ y₁ x₂ y₂ X₁ Y₁ X₂ Y₂ X₃ Y₃ Λ : K}
    (c₁ : HasAffineCoordinates₂ P₁ x₁ y₁) (c₂ : HasAffineCoordinates₂ P₂ x₂ y₂) (hΛ : ‖Λ‖ ≤ 1)
    (hX₁ : ‖X₁‖ ≤ 1) (hX₃ : ‖X₃‖ ≤ 1)
    (d₁ : ‖x₁ - X₁‖ ≤ δ) (d₂ : ‖x₂ - X₂‖ ≤ δ) (d₃ : ‖y₁ - Y₁‖ ≤ δ) (d₄ : ‖y₂ - Y₂‖ ≤ δ)
    (hu : ‖X₂ - X₁‖ = 1) (hL : Λ * (X₂ - X₁) = Y₂ - Y₁)
    (e₃ : ‖X₃ - (Λ ^ 2 + (1 + a) - X₁ - X₂)‖ ≤ δ) (e₄ : ‖Y₃ + (Λ * (X₃ - X₁) + Y₁)‖ ≤ δ) :
    ∃ x₃ y₃, HasAffineCoordinates₂ (P₁ + P₂) x₃ y₃ ∧ ‖x₃ - X₃‖ ≤ δ ∧ ‖y₃ - Y₃‖ ≤ δ := by
  obtain ⟨h₁, rfl⟩ := c₁
  obtain ⟨h₂, rfl⟩ := c₂
  have hx : ‖x₂ - x₁‖ = 1 := by
    have : x₂ - x₁ = (X₂ - X₁) + ((x₂ - X₂) - (x₁ - X₁)) := by ring
    rw [this]; exact unit_add hu (lt_of_le_of_lt (ns d₂ d₁) hδ)
  have hx0 : x₁ ≠ x₂ := by intro h; rw [h, sub_self, norm_zero] at hx; exact zero_ne_one hx
  obtain ⟨hsl, hnd⟩ := slope_chord (a := a) (y₁ := y₁) (y₂ := y₂) hx0
  rw [WeierstrassCurve.Affine.Point.add_some hnd]
  refine ⟨_, _, ⟨_, rfl⟩, fin hδ hΛ hX₁ hX₃ d₁ d₂ d₃ ?_ e₃ e₄⟩
  refine le_of_mul_unit hx ?_
  have e : ((LegendreAffineCurve a).slope x₁ x₂ y₁ y₂ - Λ) * (x₂ - x₁) = ((y₂ - Y₂) - (y₁ - Y₁)) - Λ * ((x₂ - X₂) - (x₁ - X₁)) := by
    linear_combination hsl - hL
  rw [e]
  exact ns (ns d₄ d₃) (nm hΛ (ns d₂ d₁))
end APCl
end PadicSections.G.LocalCurveModels
