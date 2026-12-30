import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open MeasureTheory
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.UnfoldingColumnMean

theorem tsum_ind {ι X : Type} (D : Set X) (e : ι → X) (h : ∃! i, e i ∈ D) :
    ∑' i, D.indicator (1 : X → ℝ≥0∞) (e i) = 1 := by
  obtain ⟨i, hi, hu⟩ := h
  rw [tsum_eq_single i]
  · simp [hi]
  · intro j hj
    exact Set.indicator_of_notMem (fun hm => hj (hu j hm)) _

theorem lint_ind {X : Type} [MeasurableSpace X] (m : Measure X) {s : Set X} (hs : MeasurableSet s) (φ : X → ℝ≥0∞) :
    ∫⁻ x in s, φ x ∂m = ∫⁻ x, s.indicator 1 x * φ x ∂m := by
  rw [← lintegral_indicator hs]
  congr with x
  by_cases h : x ∈ s <;> simp [h]

variable {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Group H]

def cj (Γ Δ : Subgroup H) (hn : ∀ γ ∈ Γ, ∀ δ ∈ Δ, γ * δ * γ⁻¹ ∈ Δ) (γ : Γ) : Δ ≃ Δ where
  toFun δ := ⟨γ.1 * δ.1 * γ.1⁻¹, hn γ.1 γ.2 δ.1 δ.2⟩
  invFun δ := ⟨γ.1⁻¹ * δ.1 * γ.1, by simpa using hn γ.1⁻¹ (inv_mem γ.2) δ.1 δ.2⟩
  left_inv δ := Subtype.ext (by simp [mul_assoc])
  right_inv δ := Subtype.ext (by simp [mul_assoc])

theorem unfoldR (ρ : H →* G) (Δ : Subgroup H) [Countable Δ] (Z : Set G) (hZi : ∀ y ∈ Z, y⁻¹ ∈ Z)
    (ν : Measure G) (hν : ∀ᵐ y ∂ν, y ∈ Z) (hr : ∀ δ ∈ Δ, ν.map (· * ρ δ) = ν) (B : Set G) (mB : MeasurableSet B)
    (hB : ∀ y ∈ Z, ∃! δ : Δ, ρ δ * y ∈ B) (u : G → ℝ≥0∞) (mu : Measurable u) :
    ∫⁻ y, u y ∂ν = ∑' δ : Δ, ∫⁻ y, B.indicator 1 y⁻¹ * u (y * ρ δ) ∂ν := by
  have mb : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mB
  calc ∫⁻ y, u y ∂ν = ∫⁻ y, ∑' δ : Δ, B.indicator 1 (ρ δ * y⁻¹) * u y ∂ν :=
        lintegral_congr_ae (hν.mono fun y hy => by
          simp only []
          rw [ENNReal.tsum_mul_right, tsum_ind B (fun δ : Δ => ρ δ * y⁻¹) (hB _ (hZi y hy)), one_mul])
    _ = ∑' δ : Δ, ∫⁻ y, B.indicator 1 (ρ δ * y⁻¹) * u y ∂ν :=
        lintegral_tsum fun δ => by
          have : Measurable fun y => B.indicator (1 : G → ℝ≥0∞) (ρ δ * y⁻¹) * u y := by fun_prop
          exact this.aemeasurable
    _ = _ := by
        congr 1; funext δ
        have m1 : Measurable fun y => B.indicator (1 : G → ℝ≥0∞) (ρ δ * y⁻¹) * u y := by fun_prop
        conv_lhs => rw [← hr δ.1 δ.2]
        rw [lintegral_map m1 (by fun_prop)]
        congr with y
        simp [mul_inv_rev]

theorem tsum_lintegral_indicator_eq_measure (ρ : H →* G) (Γ Δ : Subgroup H) [Countable Γ] [Countable Δ] (hle : Δ ≤ Γ)
    (hn : ∀ γ ∈ Γ, ∀ δ ∈ Δ, γ * δ * γ⁻¹ ∈ Δ) (Z : Set G) (hZi : ∀ y ∈ Z, y⁻¹ ∈ Z)
    (hZc : ∀ γ ∈ Γ, ∀ y ∈ Z, ρ γ * y * (ρ γ)⁻¹ ∈ Z) (ν : Measure G) (hν : ∀ᵐ y ∂ν, y ∈ Z)
    (hr : ∀ δ ∈ Δ, ν.map (· * ρ δ) = ν) (hi : ν.map (·⁻¹) = ν)
    (hc : ∀ γ ∈ Γ, ν.map (fun y => (ρ γ)⁻¹ * y * ρ γ) = ν) (B D : Set G) (mB : MeasurableSet B) (mD : MeasurableSet D)
    (hB : ∀ y ∈ Z, ∃! δ : Δ, ρ δ * y ∈ B) (hD : ∀ g, ∃! γ : Γ, ρ γ * g ∈ D) (g : G) :
    ∑' γ : Γ, ∫⁻ y, B.indicator 1 y * D.indicator 1 (y⁻¹ * (ρ γ * g)) ∂ν = ν B := by
  have mb : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mB
  have mw : Measurable (D.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mD
  have s1 : ∀ γ : Γ, ∫⁻ y, B.indicator 1 y * D.indicator 1 (y⁻¹ * (ρ γ * g)) ∂ν =
      ∫⁻ y, B.indicator 1 (ρ γ * y * (ρ γ)⁻¹) * D.indicator 1 (ρ γ * (y⁻¹ * g)) ∂ν := by
    intro γ
    have m1 : Measurable fun y => B.indicator (1 : G → ℝ≥0∞) (ρ γ * y * (ρ γ)⁻¹) * D.indicator 1 (ρ γ * (y⁻¹ * g)) := by
      fun_prop
    conv_rhs => rw [← hc γ.1 γ.2]
    rw [lintegral_map m1 (by fun_prop)]
    congr with y
    congr 2 <;> group
  have s2 : ∀ γ : Γ, ∫⁻ y, B.indicator 1 (ρ γ * y * (ρ γ)⁻¹) * D.indicator 1 (ρ γ * (y⁻¹ * g)) ∂ν =
      ∑' δ : Δ, ∫⁻ y, B.indicator 1 y⁻¹ * (B.indicator 1 (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) ∂ν := fun γ =>
    unfoldR ρ Δ Z hZi ν hν hr B mB hB _ (by fun_prop)
  have s3 : ∀ y ∈ Z, ∑' γ : Γ, ∑' δ : Δ, (B.indicator (1 : G → ℝ≥0∞) (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) = 1 := by
    intro y hy
    rw [ENNReal.tsum_comm]
    have e1 : ∀ δ : Δ, ∑' γ : Γ, (B.indicator (1 : G → ℝ≥0∞) (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) = ∑' γ : Γ, (B.indicator (1 : G → ℝ≥0∞)
          (ρ (cj Γ Δ hn γ δ) * (ρ γ * y * (ρ γ)⁻¹)) * D.indicator 1 (ρ γ * (y⁻¹ * g))) := by
      intro δ
      rw [← (Equiv.mulRight (⟨δ.1, hle δ.2⟩ : Γ)).tsum_eq]
      congr 1; funext γ
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, cj, Equiv.coe_fn_mk, map_inv]
      congr 2 <;> group
    simp_rw [e1]
    rw [ENNReal.tsum_comm]
    have e2 : ∀ γ : Γ, ∑' δ : Δ, (B.indicator (1 : G → ℝ≥0∞)
          (ρ (cj Γ Δ hn γ δ) * (ρ γ * y * (ρ γ)⁻¹)) * D.indicator 1 (ρ γ * (y⁻¹ * g))) =
          D.indicator 1 (ρ γ * (y⁻¹ * g)) := by
      intro γ
      rw [ENNReal.tsum_mul_right, (cj Γ Δ hn γ).tsum_eq fun δ : Δ => B.indicator (1 : G → ℝ≥0∞) (ρ δ * (ρ γ * y * (ρ γ)⁻¹)),
        tsum_ind B _ (hB _ (hZc γ.1 γ.2 y hy)), one_mul]
    simp_rw [e2]
    exact tsum_ind D _ (hD _)
  simp_rw [s1, s2]
  have m2 : ∀ (γ : Γ) (δ : Δ), Measurable fun y => B.indicator (1 : G → ℝ≥0∞) y⁻¹ * (B.indicator 1 (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) := fun γ δ => by fun_prop
  have s4 : ∀ γ : Γ, ∑' δ : Δ, ∫⁻ y, B.indicator 1 y⁻¹ * (B.indicator 1 (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) ∂ν = ∫⁻ y, ∑' δ : Δ, B.indicator 1 y⁻¹ * (B.indicator 1 (ρ γ * (y * ρ δ) * (ρ γ)⁻¹) *
        D.indicator 1 (ρ γ * ((y * ρ δ)⁻¹ * g))) ∂ν := fun γ => (lintegral_tsum fun δ => (m2 γ δ).aemeasurable).symm
  simp_rw [s4]
  rw [← lintegral_tsum fun γ => (Measurable.tsum fun δ => m2 γ δ).aemeasurable]
  calc _ = ∫⁻ y, B.indicator 1 y⁻¹ ∂ν := lintegral_congr_ae (hν.mono fun y hy => by
          simp only [ENNReal.tsum_mul_left]
          rw [s3 y hy, mul_one])
    _ = ν B := by
        conv_rhs => rw [← hi]
        rw [← lintegral_indicator_one mB, lintegral_map mb measurable_inv]

end GeneralLinearForms.Proofs₂.UnfoldingColumnMean
