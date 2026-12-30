import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis

theorem invTranspose_mul₁₂ {R : Type} [CommRing R] {n : ℕ} (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := by
  apply Units.ext
  simp [transposeInverse₃, Units.inv_eq_val_inv, _root_.mul_inv_rev, Matrix.transpose_mul]

theorem invTranspose_invTranspose₁₀ {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := by
  apply Units.ext
  exact Matrix.transpose_transpose _

theorem invTranspose_rational {k : Type} [Field k] [NumberField k] {n : ℕ} (γ : GL (Fin n) k) : transposeInverse₃ (rat γ : G k n) = rat (transposeInverse₃ γ) := by
  have e : (rat γ : G k n)⁻¹ = rat γ⁻¹ := (map_inv rat γ).symm
  apply Units.ext
  ext i j
  show ((rat γ : G k n).inv)ᵀ i j = _
  rw [Units.inv_eq_val_inv, e]
  rfl

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem fund (hq : ReductionTheoryDef4) (n p : ℕ) (f : G k n → ℝ≥0∞) (hf : Measurable f) (hi : IsInvariantRationalUnipotentFromRow p f)
    (D' : Set (G k n)) (hD' : MeasurableSet D') (hu : ∀ g, ∃! γ : {γ : GL (Fin n) k // IsUnipotentFromRow p γ}, rat γ.1 * g ∈ D') :
    ∫⁻ g, D'.indicator f g ∂Measure.haar = ∫⁻ g, f g ∂qm k n p := by
  rw [(hq k n p).2.2.1 _ (hf.indicator hD')]
  congr 1; funext g
  obtain ⟨γ0, h0, hu0⟩ := hu g
  rw [tsum_eq_single γ0]
  · rw [Set.indicator_of_mem h0, hi γ0.1 g γ0.2]
  · intro γ hγ
    rw [Set.indicator_of_notMem (fun h => hγ (hu0 γ h))]

theorem right_part (hq : ReductionTheoryDef4) (hu : ReductionTheoryDef5) (n p : ℕ) (f : G k n → ℝ≥0∞) (hf : Measurable f) (hi : IsInvariantRationalUnipotentFromRow p f)
    (y : G k n) : ∫⁻ g, f (g * y) ∂qm k n p = ∫⁻ g, f g ∂qm k n p := by
  obtain ⟨D, hD, hqD, hDu⟩ := (hq k n p).2.2.2
  have := (hu k n).1
  have hD' : MeasurableSet {g : G k n | g * y⁻¹ ∈ D} := (measurable_mul_const y⁻¹) hD
  have e1 : ∫⁻ g, f (g * y) ∂qm k n p = ∫⁻ g, ({g : G k n | g * y⁻¹ ∈ D}).indicator f (g * y) ∂Measure.haar := by
    rw [hqD, ← lintegral_indicator hD]
    congr 1; funext g
    simp only [Set.indicator, Set.mem_ofPred_eq, mul_inv_cancel_right]
  rw [e1, lintegral_mul_right_eq_self (fun g => ({g : G k n | g * y⁻¹ ∈ D}).indicator f g) y,
    fund hq n p f hf hi _ hD' ?_]
  intro g
  obtain ⟨γ, h1, h2⟩ := hDu (g * y⁻¹)
  exact ⟨γ, by simpa [mul_assoc] using h1, fun γ' h => h2 γ' (by simpa [mul_assoc] using h)⟩

theorem lintegral_tinv_qm_of_InvQ (hq : ReductionTheoryDef4) (hu : ReductionTheoryDef5) (n p : ℕ) (hnp : n ≤ p) (f : G k n → ℝ≥0∞) (hf : Measurable f)
    (hi : IsInvariantRationalUnipotentFromRow p f) : ∫⁻ g, f (transposeInverse₃ g) ∂qm k n p = ∫⁻ g, f g ∂qm k n p := by
  obtain ⟨D, hD, hqD, hDu⟩ := (hq k n p).2.2.2
  obtain ⟨_, hc, hmp⟩ := hu k n
  have hD' : MeasurableSet (transposeInverse₃ ⁻¹' D : Set (G k n)) := hc.measurable hD
  have e1 : ∫⁻ g, f (transposeInverse₃ g) ∂qm k n p = ∫⁻ g, (transposeInverse₃ ⁻¹' D : Set (G k n)).indicator f (transposeInverse₃ g) ∂Measure.haar := by
    rw [hqD, ← lintegral_indicator hD]
    congr 1
  rw [e1, hmp.lintegral_comp (hf.indicator hD'), fund hq n p f hf hi _ hD' ?_]
  intro g
  have hall : ∀ γ : GL (Fin n) k, IsUnipotentFromRow p γ := fun γ a b ha _ => absurd (lt_of_lt_of_le a.isLt hnp) (not_lt.2 ha)
  obtain ⟨γ, h1, h2⟩ := hDu (transposeInverse₃ g)
  refine ⟨⟨transposeInverse₃ γ.1, hall _⟩, ?_, fun γ' h => ?_⟩
  · show transposeInverse₃ (rat (transposeInverse₃ γ.1) * g) ∈ D
    rw [invTranspose_mul₁₂, invTranspose_rational, invTranspose_invTranspose₁₀]; exact h1
  · have h3 := h2 ⟨transposeInverse₃ γ'.1, hall _⟩ (by show _ ∈ D; rw [← invTranspose_rational, ← invTranspose_mul₁₂]; exact h)
    apply Subtype.ext
    show γ'.1 = transposeInverse₃ γ.1
    rw [← congrArg Subtype.val h3]
    exact (invTranspose_invTranspose₁₀ _).symm

theorem main : St_mat → ReductionTheoryDef4 → ReductionTheoryDef5 → St_right := by
  intro _ hq hu k _ _ _ n p f hf hi
  exact ⟨fun y => right_part hq hu n p f hf hi y, fun hnp => lintegral_tinv_qm_of_InvQ hq hu n p hnp f hf hi⟩

end GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance
