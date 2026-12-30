import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralBasicBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma zero_lt_modulus_of_ne_zero {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.mpr h) _

lemma measurable_ofReal_prod_modulus_diag : Measurable fun b : Tri r → 𝕜 => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)) := by
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  exact (Finset.measurable_prod _ fun a _ => (h2.comp (measurable_pi_apply _)).pow_const _).ennreal_ofReal

lemma T_meas : Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1 := by
  have := LeftTriangularIntegral.sc (𝕜 := 𝕜) (n := r)
  exact (LowerTriangularIntegration.measurable_lw.comp measurable_snd).mul measurable_fst

lemma lintegral_triangular_eq_mul_lintegral (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (c : ℝ)
    (hmap : (ν.prod ((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)))).map (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = ENNReal.ofReal c • mG μ r)
    (Φ : GL (Fin r) 𝕜 → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), Φ (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ENNReal.ofReal (∏ a : Fin r, md (p.2 (dgT a)) ^ (-(a.val : ℝ) - 1)) ∂ν.prod (Measure.pi fun _ => μ) =
      ENNReal.ofReal c * ∫⁻ x, Φ x ∂mG μ r := by
  have h := congrArg (fun m => ∫⁻ x, Φ x ∂m) hmap
  rw [lintegral_map hΦ T_meas, prod_withDensity_right measurable_ofReal_prod_modulus_diag, lintegral_smul_measure] at h
  rw [← smul_eq_mul, ← h]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_prod_modulus_diag.comp measurable_snd) (hΦ.comp T_meas)).symm
  refine lintegral_congr fun p => ?_
  simp only [Pi.mul_apply, Function.comp]
  rw [mul_comm]

lemma tr_mem {L : List CharacterEntry} {f : GL (Fin r) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (g : GL (Fin r) 𝕜) : (fun x => f (x * g)) ∈ NormalisedPrincipalSeries L :=
  ⟨SmoothFunctionsOnGL.smooth_translate_right hf.1 g, fun y t g' hy => by simp only [mul_assoc]; have := hf.2 y t (g' * g) hy; simpa only [mul_assoc] using this⟩

lemma Kb (μ : Measure 𝕜) (L : List CharacterEntry) (C : ℝ)
    (hC : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) L, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) →
      Integrable (fun x => f (wl r * nN x)) (Measure.pi fun _ => μ) ∧ ∫ x, ‖f (wl r * nN x)‖ ∂(Measure.pi fun _ => μ) ≤ C * B)
    (F : GL (Fin r) 𝕜 → ℂ) (hF : F ∈ NormalisedPrincipalSeries L) (B : ℝ) (hB : ∀ o, IsUnitaryGL o → ‖F o‖ ≤ B) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) :
    ∫⁻ z, ‖F (wl r * nN z * o)‖ₑ ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨h1, h2⟩ := hC _ (tr_mem hF o) B (fun o' ho' => hB _ (SmoothIwasawaBounds.unitary_mul ho' ho))
  rw [← ofReal_integral_norm_eq_lintegral_enorm h1]
  exact ENNReal.ofReal_le_ofReal h2

lemma gl_diagonal_eq_diagonalUnit {t : Fin r → 𝕜} (ht : ∀ i, t i ≠ 0) : gm (of.symm (diagonal t) : Mx r 𝕜) = dg fun i => Units.mk0 _ (ht i) :=
  LastRowIntegrationFormula.gm_eq _ (by simp [dg])

lemma expo (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) (e : Fin r → ℝ) :
    ENNReal.ofReal (∏ i : Fin r, x i ^ (e i + ((r : ℝ) - 1) / 2 - i.val)) * ENNReal.ofReal (∏ i : Fin r, x i ^ (2 * (i.val : ℝ) - r)) =
      ENNReal.ofReal (∏ i : Fin r, x i ^ (e i + i.val - ((r : ℝ) + 1) / 2)) := by
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hx i) _).le), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (hx i)]; congr 1; ring

end GeneralLinearForms.Proofs₂.TriangularIntegralBasicBound
