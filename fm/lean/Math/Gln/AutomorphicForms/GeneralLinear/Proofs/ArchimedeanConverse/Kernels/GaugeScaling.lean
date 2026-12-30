import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeClass.DominatedIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.Differences
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelGaugeIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.L_j35
open GeneralLinearForms.Proofs₂.DominatedFamilyIntegral (kd_comp_mul_left swap measurable_toUnit extendZero_eq_ite)
open GeneralLinearForms.Proofs₂.KernelRapidDecay (bn_mul_le_mul_bn bn_le_of_Bn)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one groupNorm_continuous)

variable {n : ℕ}

theorem bpos (g : GL (Fin n) ℝ) : 0 < bn g := lt_of_lt_of_le one_pos (groupNorm_ge_one g)

theorem nnOf {Φ : GL (Fin n) ℝ → ℂ} {D : ℝ} {r : ℕ} (hD : ∀ g, ‖Φ g‖ ≤ D * bn g ^ r) : 0 ≤ D := by
  by_contra h
  have := mul_neg_of_neg_of_pos (not_le.1 h) (pow_pos (bpos (1 : GL (Fin n) ℝ)) r)
  linarith [norm_nonneg (Φ 1), hD 1]

theorem growth_of_polynomial_bound {Φ : GL (Fin n) ℝ → ℂ} (hc : Continuous Φ) {D : ℝ} {r : ℕ} (hD : ∀ g, ‖Φ g‖ ≤ D * bn g ^ r) :
    LG (MonoidHom.id _) Φ := by
  have hD0 := nnOf hD
  refine ⟨r, fun g => ⟨hc.comp (continuous_const.mul continuous_id), D * bn g ^ r * (1 + 2 * (n : ℝ) ^ 2) ^ r, fun x C hC hx => ?_⟩⟩
  simp only [MonoidHom.id_apply]
  have h1 : bn x ≤ (1 + 2 * (n : ℝ) ^ 2) * C := by
    have := bn_le_of_Bn hx
    nlinarith [sq_nonneg (n : ℝ)]
  have h2 : bn (g * x) ≤ bn g * ((1 + 2 * (n : ℝ) ^ 2) * C) :=
    (bn_mul_le_mul_bn g x).trans (mul_le_mul_of_nonneg_left h1 (bpos g).le)
  calc ‖Φ (g * x)‖ ≤ D * bn (g * x) ^ r := hD _
    _ ≤ D * (bn g * ((1 + 2 * (n : ℝ) ^ 2) * C)) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bpos _).le h2 r) hD0
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem lg_integral_of_dominated {X : Type} [MeasurableSpace X] (ν : Measure X) (F : X → GL (Fin n) ℝ → ℂ) (V : X → ℝ) (r : ℕ)
    (hc : ∀ x, Continuous (F x)) (hm : ∀ g, Measurable fun x => F x g) (hb : ∀ x g, ‖F x g‖ ≤ V x * bn g ^ r)
    (hV : Integrable V ν) : LG (MonoidHom.id _) fun g => ∫ x, F x g ∂ν := by
  have := GeneralLinearForms.Proofs₂.KernelRapidDecay.fc (n := n)
  have hV0 : ∀ x, 0 ≤ V x := fun x => nnOf (hb x)
  refine growth_of_polynomial_bound (D := ∫ x, V x ∂ν) (r := r) (continuous_iff_continuousAt.2 fun g0 => ?_) fun g => ?_
  · refine continuousAt_of_dominated (F := fun g x => F x g) (bound := fun x => V x * (bn g0 + 1) ^ r)
      (Eventually.of_forall fun g => (hm g).aestronglyMeasurable) ?_ (hV.mul_const _) (ae_of_all _ fun x => (hc x).continuousAt)
    have hU : ∀ᶠ g in 𝓝 g0, bn g < bn g0 + 1 := groupNorm_continuous.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hU] with g hg
    refine ae_of_all _ fun x => le_trans (hb x g) (mul_le_mul_of_nonneg_left ?_ (hV0 x))
    exact pow_le_pow_left₀ (bpos g).le hg.le r
  · rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hV.mul_const _) (ae_of_all _ fun x => hb x g)

theorem gaugeClass_mul_const {L : List CharacterEntry} {w : GL (Fin n) ℝ → ℂ} (hw : GG volume (MonoidHom.id _) L w) (c : ℂ) :
    GG volume (MonoidHom.id _) L fun g => w g * c := by
  obtain ⟨⟨r, h⟩, hfe⟩ := hw
  refine ⟨⟨r, fun g => ⟨(h g).1.mul continuous_const, ?_⟩⟩, fun i k₀ hk a Ψ g => ?_⟩
  · obtain ⟨B, hB⟩ := (h g).2
    refine ⟨B * ‖c‖, fun x C hC hx => ?_⟩
    rw [norm_mul]
    calc _ ≤ B * C ^ r * ‖c‖ := mul_le_mul_of_nonneg_right (hB x C hC hx) (norm_nonneg _)
      _ = _ := by ring
  · have := hfe i k₀ hk a Ψ g
    have e1 : ∀ (A B D : GL (Fin n) ℝ → ℂ) (u : GL (Fin n) ℝ → ℂ), GeneralLinearIntegral volume (fun x => A x * (u x * c) * B x * D x) =
        GeneralLinearIntegral volume (fun x => A x * u x * B x * D x) * c := fun A B D u => by
      rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]; congr 1; funext x; ring
    rw [e1 (fun x => Ψ x.val) _ _ (fun x => w (g * (MonoidHom.id _) x)), e1 (fun y => MatrixFourierTransform₂ volume Ψ y.val) _ _ (fun y => w (g * (MonoidHom.id _) y⁻¹)), this]

end GeneralLinearForms.Proofs₂.KernelGaugeIntegral
