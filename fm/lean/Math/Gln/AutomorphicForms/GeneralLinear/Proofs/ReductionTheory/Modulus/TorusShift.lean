import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.RepresentativesMeasure

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentModulus

variable {X : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [MeasurableInv X]

theorem shift_gen (μ ν : Measure X) [μ.IsMulLeftInvariant] [SFinite μ] [SFinite ν]
    (hinv : ν.map (·⁻¹) = ν) (P : X → Prop) (hP : ∀ᵐ z ∂ν, P z)
    (f : X → ℝ≥0∞) (hf : Measurable f) (hfi : ∀ z g, P z → f (z * g) = f g)
    (D : Set X) (hDm : MeasurableSet D) (w1 : ∀ g, ν {z | z * g ∈ D} = 1)
    (T : X) (c : ℝ≥0∞) (hdg : ν.map (fun y => T⁻¹ * y * T) = c • ν) :
    ∫⁻ g, D.indicator (fun g => f (T * g)) g ∂μ = c * ∫⁻ g, D.indicator f g ∂μ := by
  have hD2m : MeasurableSet {g : X | T⁻¹ * g ∈ D} := (measurable_const_mul T⁻¹) hDm
  have w2 : ∀ g, ν {z | z * g ∈ {g : X | T⁻¹ * g ∈ D}} = c := by
    intro g
    have e : {z | z * g ∈ {g : X | T⁻¹ * g ∈ D}} = (fun y => T⁻¹ * y * T) ⁻¹' {w | w * (T⁻¹ * g) ∈ D} := by
      ext z; simp [mul_assoc]
    have hcm : Measurable fun y : X => T⁻¹ * y * T := (measurable_mul_const T).comp (measurable_const_mul T⁻¹)
    have hS : MeasurableSet {w : X | w * (T⁻¹ * g) ∈ D} := (measurable_mul_const _) hDm
    rw [e, ← Measure.map_apply hcm hS, hdg, Measure.smul_apply, w1, smul_eq_mul, mul_one]
  have sw := swap_id μ ν hinv P hP f hf hfi D {g : X | T⁻¹ * g ∈ D} hDm hD2m
  simp_rw [w1, w2, mul_one] at sw
  rw [lintegral_mul_const _ (hf.indicator hDm)] at sw
  rw [mul_comm, sw, ← lintegral_mul_left_eq_self (fun g => {g : X | T⁻¹ * g ∈ D}.indicator f g) T]
  congr 1; funext g
  by_cases h : g ∈ D <;> simp [Set.indicator, h]

theorem fin_gen (μ ν : Measure X) [μ.IsMulLeftInvariant] [SFinite μ] [SFinite ν]
    (hinv : ν.map (·⁻¹) = ν) (P : X → Prop) (hP : ∀ᵐ z ∂ν, P z)
    (M : Set X) (hMm : MeasurableSet M) (hMi : ∀ z g, P z → (z * g ∈ M ↔ g ∈ M))
    (D : Set X) (hDm : MeasurableSet D) (w1 : ∀ g, ν {z | z * g ∈ D} = 1)
    (K : Set X) (hKm : MeasurableSet K) (wK : ∀ g ∈ M, 1 ≤ ν {z | z * g ∈ K}) :
    (μ.restrict D) M ≤ μ K := by
  have hH : Measurable (M.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hMm
  have hHi : ∀ z g, P z → M.indicator (1 : X → ℝ≥0∞) (z * g) = M.indicator 1 g := by
    intro z g hz
    by_cases h : g ∈ M
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hMi z g hz).2 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hMi z g hz).1 h'))]
  calc (μ.restrict D) M = ∫⁻ g, M.indicator 1 g ∂(μ.restrict D) := (lintegral_indicator_one hMm).symm
    _ = ∫⁻ g, D.indicator (M.indicator 1) g ∂μ := (lintegral_indicator hDm _).symm
    _ ≤ ∫⁻ g, D.indicator (M.indicator 1) g * ν {z | z * g ∈ K} ∂μ := by
        apply lintegral_mono
        intro g
        dsimp only
        by_cases hg : g ∈ D ∧ g ∈ M
        · rw [Set.indicator_of_mem hg.1, Set.indicator_of_mem hg.2, Pi.one_apply, one_mul]
          exact wK g hg.2
        · have : D.indicator (M.indicator (1 : X → ℝ≥0∞)) g = 0 := by
            by_cases h1 : g ∈ D
            · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h2 => hg ⟨h1, h2⟩)]
            · rw [Set.indicator_of_notMem h1]
          rw [this, zero_mul]
    _ = ∫⁻ g, K.indicator (M.indicator 1) g * ν {z | z * g ∈ D} ∂μ := swap_id μ ν hinv P hP _ hH hHi D K hDm hKm
    _ = ∫⁻ g, K.indicator (M.indicator 1) g ∂μ := by
        congr 1; funext g; rw [w1, mul_one]
    _ ≤ ∫⁻ g, K.indicator 1 g ∂μ := by
        apply lintegral_mono
        intro g
        by_cases h1 : g ∈ K
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
          by_cases h2 : g ∈ M
          · rw [Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h2]; exact bot_le
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]
    _ = μ K := lintegral_indicator_one hKm

theorem mul_split (y g z : X) : z * g = z * y⁻¹ * (y * g) := by group

theorem mul_mem_saturation_iff (U O : Set X) (hmul : ∀ a b, a ∈ U → b ∈ U → a * b ∈ U) (hinvU : ∀ a, a ∈ U → a⁻¹ ∈ U)
    (z g : X) (hz : z ∈ U) : (z * g ∈ {g : X | ∃ y, y ∈ U ∧ y * g ∈ O}) ↔ g ∈ {g : X | ∃ y, y ∈ U ∧ y * g ∈ O} := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y * z, hmul _ _ hy hz, by rw [mul_assoc]; exact h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y * z⁻¹, hmul _ _ hy (hinvU _ hz), by rw [mul_assoc, inv_mul_cancel_left]; exact h⟩

theorem M_eq (U O : Set X) :
    {g : X | ∃ y, y ∈ U ∧ y * g ∈ O} = U⁻¹ * O := by
  ext g
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y⁻¹, by rw [Set.mem_inv, inv_inv]; exact hy, y * g, h, by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a⁻¹, ha, ?_⟩
    rw [inv_mul_cancel_left]; exact hb

end GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
