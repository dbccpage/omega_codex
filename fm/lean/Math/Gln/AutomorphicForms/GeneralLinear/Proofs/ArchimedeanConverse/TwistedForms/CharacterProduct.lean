import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TwistedForms.CharacterAtInfinity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.DeterminantLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.FactorizationKernelMean

theorem gaugeClass_mul_right_invariant {n : ℕ} {H : Type} [Group H] (μ : Measure ℝ) (j : GL (Fin n) ℝ →* H) (L : List CharacterEntry) (w r : H → ℂ) (hr : ∀ g x, r (g * j x) = r g) (hw : GG μ j L w) :
    GG μ j L fun g => w g * r g := by
  refine ⟨?_, fun i k₀ hk a Ψ g => ?_⟩
  · obtain ⟨r0, h⟩ := hw.1
    refine ⟨r0, fun g => ⟨?_, ?_⟩⟩
    · simp only [hr]; exact (h g).1.mul continuous_const
    · obtain ⟨B, hB⟩ := (h g).2
      refine ⟨B * ‖r g‖, fun x C hC hx => ?_⟩
      show ‖w (g * j x) * r (g * j x)‖ ≤ _
      rw [hr, norm_mul]
      calc ‖w (g * j x)‖ * ‖r g‖ ≤ B * C ^ r0 * ‖r g‖ := mul_le_mul_of_nonneg_right (hB x C hC hx) (norm_nonneg _)
        _ = B * ‖r g‖ * C ^ r0 := by ring
  · have := hw.2 i k₀ hk a Ψ g
    have e1 : ∀ (K : ℝˣ → ℂ) (f : GL (Fin n) ℝ → ℂ) (p : GL (Fin n) ℝ → ℝˣ) (c : GL (Fin n) ℝ → ℝ) (q : GL (Fin n) ℝ → GL (Fin n) ℝ),
        GeneralLinearIntegral μ (fun x => f x * (w (g * j (q x)) * r (g * j (q x))) * K (p x) * (c x : ℝ)) = r g * GeneralLinearIntegral μ (fun x => f x * w (g * j (q x)) * K (p x) * (c x : ℝ)) := fun K f p c q => by
      rw [← GeneralLinearForms.Proofs₂.WhittakerTranslation.glIntegral_const_mul₂]
      congr 1; funext x; rw [hr]; ring
    rw [e1 _ (fun x => Ψ x.val) (fun x => a * ArchimedeanWhittaker.dt x) _ (fun x => x), e1 _ (fun y => MatrixFourierTransform₂ μ Ψ y.val) (fun y => a / ArchimedeanWhittaker.dt y) _ (fun y => y⁻¹), this]

theorem character_sq (X : ℝˣ) : ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) X * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) X = 1 := by
  rw [character_at_infinity_eq]; split_ifs <;> simp

theorem character_mul₄ (X Y : ℝˣ) : ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (X * Y) = ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) X * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) Y := by
  rw [character_at_infinity_eq, character_at_infinity_eq, character_at_infinity_eq, Units.val_mul]
  rcases lt_or_gt_of_ne X.ne_zero with hX | hX <;> rcases lt_or_gt_of_ne Y.ne_zero with hY | hY
  · simp [mul_pos_of_neg_of_neg hX hY, hX.not_gt, hY.not_gt]
  · simp [(mul_neg_of_neg_of_pos hX hY).not_gt, hX.not_gt, hY]
  · simp [(mul_neg_of_pos_of_neg hX hY).not_gt, hX, hY.not_gt]
  · simp [mul_pos hX hY, hX, hY]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem gg_character_product (hP : WeakEquationPermTranslateInvariance) (hsd : IsSelfDualMeasure (volume : Measure ℝ)) (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (L : List CharacterEntry) (Φ s : G k n → ℂ) (hΦ : GG volume (jA A τ) L Φ)
    (hs : ∀ g x, s (g * jA A τ x) = ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (ArchimedeanWhittaker.dt x) * s g) : GG volume (jA A τ) (L.map (· + ((1 : ℤ), (0 : ℂ)))) fun g => Φ g * s g := by
  let δ : G k n →* ℝˣ := (GeneralLinearGroup.det).comp (gA A τ)
  have hδ : ∀ y, δ (jA A τ y) = ArchimedeanWhittaker.dt y := fun y => by
    show GeneralLinearGroup.det (gA A τ (jA A τ y : G k n)) = _
    rw [placeComponent_placeEmbed hc, if_pos rfl]; rfl
  have h1 := gaugeClass_mul_right_invariant volume (jA A τ) L Φ (fun g => s g * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (δ g)) (fun g x => by
    show s (g * jA A τ x) * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (δ (g * jA A τ x)) = _
    rw [hs, map_mul, hδ, character_mul₄]
    linear_combination (s g * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (δ g)) * character_sq (ArchimedeanWhittaker.dt x)) hΦ
  have h2 := (hP ℝ volume hsd n _ (jA A τ) L _ h1).2.2.2 δ ((1 : ℤ), (0 : ℂ)) hδ
  have e : (fun g => Φ g * (s g * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (δ g)) * ArchimedeanWhittaker.ch (𝕜 := ℝ) ((1 : ℤ), (0 : ℂ)) (δ g)) = fun g => Φ g * s g := funext fun g => by
    linear_combination (Φ g * s g) * character_sq (δ g)
  rwa [e] at h2

end GeneralLinearForms.Proofs₂.CharacterTwist₂
