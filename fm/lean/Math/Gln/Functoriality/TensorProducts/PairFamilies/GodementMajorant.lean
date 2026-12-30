import Gln.Functoriality.TensorProducts.PairFamilies.GodementBounds
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementStepBounds
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {C : CF 𝕜}
def GodementIntegrand₂ (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) (h : G 𝕜 n) : ℂ :=
  Φ (hy h 0 g) * W h⁻¹ * (χ (dt h) * ab (dt h) ((n + 1) / 2))
theorem godementSection_eq_integral_Ig (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) :
    GodementSection χ W Φ g = χ (dt g) * ab (dt g) (n / 2) * ∫ h, GodementIntegrand₂ χ W Φ g h ∂μG 𝕜 n := rfl
theorem dom {p : Fin n → PP C} {d : Fin n → ℝ} {f : ℂ → Fn 𝕜 n} (hsec : ∀ τ, IsLowerBorelSection (inducingCharacterOnLine C p d τ) (f τ))
    (hfc : Continuous (Function.uncurry f)) (p₀ : PP C) (d₀ : ℝ) {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} (hΦ : HasFullRankSupport Φ) (R : ℝ)
    {S : Set (G 𝕜 (n + 1))} (hS : IsCompact S) :
    ∃ H : G 𝕜 n → ℝ, Integrable H (μG 𝕜 n) ∧ ∀ τ : ℂ, ‖τ‖ ≤ R → ∀ g ∈ S, ∀ h : G 𝕜 n,
      ‖GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g h‖ ≤ H h := by
  obtain ⟨ε, ε0, hε⟩ := fr_eps hΦ hS
  obtain ⟨K₀, N, K0, hK⟩ := fbd hsec hfc R
  set A : ℝ := (dk 𝕜 : ℝ) * (‖p₀.2‖ + |R| * |d₀| + ((n : ℝ) + 1) / 2) with hA
  have A0 : 0 ≤ A := by positivity
  have hQ : ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.HasPolynomialGrowthAwayFromDetZero ε fun h : G 𝕜 n => K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N * (‖dt h‖ ^ (-A) + ‖dt h‖ ^ A) :=
    ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.HasPolynomialGrowthAwayFromDetZero.const K0).mul ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.PG_hL_of_pos ε0).pow N)).mul ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.PG_norm_dt_rpow ε0 (-A)).add (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.PG_norm_dt_rpow ε0 A))
  obtain ⟨D, hD⟩ := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.base_int (𝕜 := 𝕜) (m := n) ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds
  obtain ⟨-, C', q, C0, hC'⟩ := hQ.mul (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.PG_norm_dt_rpow ε0 (-(dk 𝕜 * n : ℕ)))
  obtain ⟨c, c0, hc⟩ := G4.norm_comp_hy_le_wt_of_isCompact Φ (D + q) hS
  refine ⟨fun h => c * C' * (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ph0 D (EuclideanFourierIntegrals.mv h) * ‖dt h‖ ^ (dk 𝕜 * n)), hD.const_mul _, fun τ hτ g hg h => ?_⟩
  have p0 := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.decayWeight_pos D (EuclideanFourierIntegrals.mv h)
  by_cases hz : Φ (hy h 0 g) = 0
  · simp only [GodementIntegrand₂, hz, zero_mul, norm_zero]; positivity
  have hx := hε g hg h hz
  have dpos : 0 < ‖dt h‖ := ε0.trans_le hx
  have e1 : ‖C.ch p₀.1 (p₀.2 + τ * d₀) (dt h) * ab (dt h) ((n + 1) / 2)‖ ≤ ‖dt h‖ ^ (-A) + ‖dt h‖ ^ A := by
    rw [norm_mul, G4.norm_characterFamily_eq_rpow C _ _ (G4.determinant_ne_zero h), G4.ab_norm (G4.determinant_ne_zero h), ← Real.rpow_add dpos]
    have r1 : |(p₀.2 + τ * (d₀ : ℂ)).re| ≤ ‖p₀.2‖ + |R| * |d₀| := by
      rw [Complex.add_re, Complex.re_mul_ofReal]
      refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm τ).trans (hτ.trans (le_abs_self R))) (abs_nonneg _)
    have r2 : (((n : ℂ) + 1) / 2).re = ((n : ℝ) + 1) / 2 := by simp
    have d0 : (0 : ℝ) ≤ dk 𝕜 := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by positivity
    obtain ⟨a1, a2⟩ := abs_le.1 r1
    refine CyclicBaseChange.I.GodementUniformBounds.rpow_le_rpow_add_rpow dpos ?_ ?_
    · rw [r2, hA]; nlinarith
    · rw [r2, hA]; nlinarith
  have e2 : ‖f τ h⁻¹‖ ≤ K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N := by rw [← localHeight_inv₂ h]; exact hK τ hτ h⁻¹
  have e3 := hc g hg h
  have h1 := hC' h hx
  beta_reduce at h1
  have t : ‖dt h‖ ^ (-((dk 𝕜 * n : ℕ) : ℝ)) = (‖dt h‖ ^ (dk 𝕜 * n))⁻¹ := by
    rw [Real.rpow_neg dpos.le, Real.rpow_natCast]
  rw [t, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  have w : G4.wt (D + q) h.val = ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ph0 (D + q) (EuclideanFourierIntegrals.mv h) := rfl
  have Q0 : 0 ≤ K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N * (‖dt h‖ ^ (-A) + ‖dt h‖ ^ A) := hQ.1 h
  calc ‖GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g h‖
      = ‖Φ (hy h 0 g)‖ * ‖f τ h⁻¹‖ * ‖C.ch p₀.1 (p₀.2 + τ * d₀) (dt h) * ab (dt h) ((n + 1) / 2)‖ := by
        simp only [GodementIntegrand₂, norm_mul]
    _ ≤ (c * G4.wt (D + q) h.val) * (K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N) * (‖dt h‖ ^ (-A) + ‖dt h‖ ^ A) := by
        have w0 := G4.wt_nn (𝕜 := 𝕜) (D + q) h.val
        have l0 := ArchimedeanWhittakerTheory.Jac.one_le_hL₂ h
        have c1 : 0 ≤ c * G4.wt (D + q) h.val := mul_nonneg c0 w0
        have c2 : 0 ≤ K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N := mul_nonneg K0 (pow_nonneg (by linarith) _)
        exact mul_le_mul (mul_le_mul e3 e2 (norm_nonneg _) c1) e1 (norm_nonneg _) (mul_nonneg c1 c2)
    _ = (c * ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ph0 (D + q) (EuclideanFourierIntegrals.mv h)) * (K₀ * ArchimedeanWhittakerTheory.Jac.hL h ^ N * (‖dt h‖ ^ (-A) + ‖dt h‖ ^ A)) := by rw [w]; ring
    _ ≤ (c * ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ph0 (D + q) (EuclideanFourierIntegrals.mv h)) * (C' * (1 + ‖EuclideanFourierIntegrals.mv h‖) ^ q * ‖dt h‖ ^ (dk 𝕜 * n)) := by
        have := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.decayWeight_pos (D + q) (EuclideanFourierIntegrals.mv h)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by unfold ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ph0; rw [pow_add]; field_simp
end FontaineMazurTheory.Z.P
