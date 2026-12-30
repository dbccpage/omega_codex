import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ResidueFormula

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {Δ : CoordinateDerivation₂ C}
variable (hc : C.HasLaurentCoefficients)
variable (hC3 : ∀ (V : C.CurvePlace₂) (τ : C.F) (j : ℤ) (f : C.F), B.IsUnif V τ →
    C.cf V τ (j + 1) (Δ.dr f / Δ.dr τ) = -(j : Ω) * C.cf V τ j f)

include hc hC3 in
theorem valuation_deriv_div_deriv_le_one {V : C.CurvePlace₂} {τ : C.F} (ht : B.IsUnif V τ) {f : C.F} (hf : f ∈ V.1) :
    V.1.valuation (Δ.dr f / Δ.dr τ) ≤ 1 := by
  have h3 := (hc V τ ht).2.2.1
  have hf' : V.1.valuation f ≤ V.1.valuation τ ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff f).2 hf
  have hz := (h3 f 0).1 hf'
  have : V.1.valuation (Δ.dr f / Δ.dr τ) ≤ V.1.valuation τ ^ (-(0 : ℤ)) := by
    rw [h3]
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
    rw [hC3 V τ i f ht]
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ i by omega) with h0 | h0
    · rw [← h0]; simp
    · rw [hz i h0, mul_zero]
  rwa [neg_zero, zpow_zero] at this

include hc in
theorem coeff_inv_unif {V : C.CurvePlace₂} {τ : C.F} (ht : B.IsUnif V τ) (j : ℤ) :
    C.cf V τ j τ⁻¹ = if j = 1 then 1 else 0 := by
  have hτ : τ ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  have e := Cv.laurentCoeff_uniformizer_mul hc ht τ⁻¹ (j - 1)
  rw [mul_inv_cancel₀ hτ, sub_add_cancel, ← map_one (algebraMap Ω C.F),
    Cv.laurentCoeff_algebraMap hc ht] at e
  rw [← e]
  split_ifs <;> first | rfl | omega

include hc hC3 in
theorem residue_indep_unif_of_simple_pole {V : C.CurvePlace₂} {τ σ : C.F} (hτ : B.IsUnif V τ) (hσ : B.IsUnif V σ)
    (hdτ : Δ.dr τ ≠ 0) (hdσ : Δ.dr σ ≠ 0) {h : C.F}
    (hv : V.1.valuation (h / Δ.dr τ) ≤ V.1.valuation τ ^ (-(1 : ℤ))) :
    C.cf V τ 1 (h / Δ.dr τ) = C.cf V σ 1 (h / Δ.dr σ) := by
  have hτ0 : τ ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V hτ
  have hσ0 : σ ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V hσ
  have hγ : V.1.valuation σ = V.1.valuation τ := le_antisymm (hτ.2 σ hσ.1) (hσ.2 τ hτ.1)
  have hγ0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  set x := h / Δ.dr τ with hxdef
  set c := C.cf V τ 1 x with hcdef
  set y := x - algebraMap Ω C.F c * τ⁻¹ with hydef
  have hy : V.1.valuation y ≤ 1 := by
    have h3 := (hc V τ hτ).2.2.1 y 0
    rw [neg_zero, zpow_zero] at h3
    apply h3.2
    intro j hj
    have hyx : y = (-c) • τ⁻¹ + x := by rw [hydef, Algebra.smul_def, map_neg]; ring
    rw [hyx, (hc V τ hτ).2.1 j (-c) τ⁻¹ x, coeff_inv_unif hc hτ j]
    have hx := ((hc V τ hτ).2.2.1 x 1).1 hv
    by_cases hj1 : j = 1
    · subst hj1; rw [if_pos rfl, mul_one, ← hcdef, neg_add_cancel]
    · rw [if_neg hj1, hx j (by omega), mul_zero, add_zero]
  set u := σ / τ with hudef
  have hu1 : V.1.valuation u = 1 := by rw [hudef, map_div₀, hγ, div_self hγ0]
  have hu : u ∈ V.1 := (V.1.valuation_le_one_iff u).1 hu1.le
  have hσu : σ = u * τ := by rw [hudef]; field_simp
  have hdσ_eq : Δ.dr σ = u * Δ.dr τ + τ * Δ.dr u := by
    rw [hσu, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
  set g := Δ.dr u / Δ.dr σ with hgdef
  have hg : V.1.valuation g ≤ 1 := valuation_deriv_div_deriv_le_one hc hC3 hσ hu
  set w := Δ.dr τ / Δ.dr σ with hwdef
  have hw : V.1.valuation w = 1 := by
    rw [hwdef, map_div₀, Δ.hK V τ hτ, Δ.hK V σ hσ, hγ, div_self (zpow_ne_zero _ hγ0)]
  have huw : u * w - 1 = -(τ * g) := by
    rw [hwdef, hgdef, eq_neg_iff_add_eq_zero]
    field_simp
    first | linear_combination -hdσ_eq | linear_combination hdσ_eq
  have huw0 : C.cf V σ 0 (u * w) = 1 := by
    have e1 : u * w = 1 + (u * w - 1) := by ring
    have h3 := (hc V σ hσ).2.2.1 (u * w - 1) (-1)
    rw [neg_neg, zpow_one, hγ] at h3
    have hz := h3.1 (by rw [huw, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_right' hg)
    rw [e1, Cv.laurentCoeff_add hc hσ, hz 0 (by norm_num), ← map_one (algebraMap Ω C.F),
      Cv.laurentCoeff_algebraMap hc hσ]
    simp
  have hyw : C.cf V σ 1 (y * w) = 0 := by
    have h3 := (hc V σ hσ).2.2.1 (y * w) 0
    rw [neg_zero, zpow_zero] at h3
    exact h3.1 (by rw [map_mul, hw, mul_one]; exact hy) 1 (by norm_num)
  have hsplit : h / Δ.dr σ = c • (σ⁻¹ * (u * w)) + y * w := by
    rw [Algebra.smul_def, hydef, hxdef, hwdef, hudef]
    field_simp
    ring
  rw [hsplit, (hc V σ hσ).2.1 1 c _ _, hyw, add_zero]
  have e2 := Cv.laurentCoeff_uniformizer_mul hc hσ (σ⁻¹ * (u * w)) 0
  rw [← mul_assoc, mul_inv_cancel₀ hσ0, one_mul, huw0, zero_add] at e2
  rw [← e2, mul_one]

end PadicSections.G.Mv
