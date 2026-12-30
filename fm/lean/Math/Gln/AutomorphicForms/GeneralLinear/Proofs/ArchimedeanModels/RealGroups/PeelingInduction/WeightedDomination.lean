import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.IntegralSwap
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.NormLeftMultiplication
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.MatrixTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerMellinFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (Hyp groupNorm_ge_one Bn_bn_self groupNorm_continuous continuous_of_smoothAt_id)
open GeneralLinearForms.Proofs₂.WhittakerCutoffKernel (bn_le_of_Bn₂ bn_mul_left_le_const_mul)
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (lam cw tr_int IGc_iff_integrable_cw vl isOpenEmbedding_vl₂ measurableEmbedding_vl)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem moderateGrowth_entryNorm_pow (M : ℕ) : LG (MonoidHom.id (GL (Fin n) 𝕜)) (fun h => ((bn h ^ M : ℝ) : ℂ)) := by
  refine ⟨M, fun g => ⟨?_, ?_⟩⟩
  · exact continuous_ofReal.comp ((groupNorm_continuous.comp (continuous_const.mul continuous_id)).pow M)
  · obtain ⟨M0, h0, hb⟩ := bn_mul_left_le_const_mul g
    refine ⟨(M0 * (1 + n * (n * 2))) ^ M, fun x C hC hx => ?_⟩
    have h1 : 0 ≤ bn (g * x) := by linarith [groupNorm_ge_one (g * x)]
    have h2 : bn (g * x) ≤ M0 * (1 + n * (n * 2)) * C := by
      refine (hb x).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((bn_le_of_Bn₂ hx).trans ?_) h0
      have : (0 : ℝ) ≤ n * (n * 2) := by positivity
      nlinarith
    rw [MonoidHom.id_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1 M), ← mul_pow]
    exact pow_le_pow_left₀ h1 h2 M

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

structure IsIntegrableWeight (e : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) (w : GL (Fin n) 𝕜 → ℂ) : Prop where
  ce : Continuous e
  integrableMulPow : ∀ M : ℕ, Integrable (fun x => w x * ((bn (e x) ^ M : ℝ) : ℂ)) (lam μ)

theorem wt1 (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hμ : μ.IsAddHaarMeasure) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k) (ρ : ℝ) (g : GL (Fin n) 𝕜) :
    IsIntegrableWeight μ (fun x => g * x) (cw fun x => Ψ x.val * k (dt x) * (md (dt x).val ^ ρ : ℝ)) := by
  refine ⟨continuous_const.mul continuous_id, fun M => ?_⟩
  obtain ⟨σ, _, _, _, h⟩ := hgi 𝕜 μ hμ n _ (MonoidHom.id _) _ (moderateGrowth_entryNorm_pow M) ρ Ψ g
  refine ((IGc_iff_integrable_cw μ _).1 (h k hk).1).congr (Eventually.of_forall fun x => ?_)
  simp only [cw, MonoidHom.id_apply]
  ring

theorem wt2 (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hμ : μ.IsAddHaarMeasure) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k) (ρ : ℝ) (g : GL (Fin n) 𝕜) :
    IsIntegrableWeight μ (fun x => g * x⁻¹) (cw fun x => Ψ x.val * k (dt x)⁻¹ * (md (dt x).val ^ ρ : ℝ)) := by
  refine ⟨continuous_const.mul continuous_inv, fun M => ?_⟩
  obtain ⟨σ, _, _, _, h⟩ := hgi 𝕜 μ hμ n _ (MonoidHom.id _) _ (moderateGrowth_entryNorm_pow M) ρ Ψ g
  refine ((IGc_iff_integrable_cw μ _).1 (h k hk).2).congr (Eventually.of_forall fun x => ?_)
  simp only [cw, MonoidHom.id_apply]
  ring

theorem IsIntegrableWeight.wm {e : GL (Fin n) 𝕜 → GL (Fin n) 𝕜} {w : GL (Fin n) 𝕜 → ℂ} (W : IsIntegrableWeight μ e w) : AEStronglyMeasurable w (lam μ) := by
  refine (W.integrableMulPow 0).aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
  simp

theorem IsIntegrableWeight.ib {e : GL (Fin n) 𝕜 → GL (Fin n) 𝕜} {w : GL (Fin n) 𝕜 → ℂ} (W : IsIntegrableWeight μ e w) (c : ℝ) (M : ℕ) :
    Integrable (fun x => ‖w x‖ * (c * bn (e x) ^ M)) (lam μ) := by
  refine ((W.integrableMulPow M).norm.const_mul c).congr (Eventually.of_forall fun x => ?_)
  have h1 : 0 ≤ bn (e x) := by linarith [groupNorm_ge_one (e x)]
  simp only []
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1 M)]
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {l : ℕ} {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}
  {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ} {p p' : Multiset ℂ} {σ₀ : ℝ} {H : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ)}

theorem ext_fn (hH : IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H) (i : ℤ) (s : ℂ) : ∃ Λ : X →ₗ[ℂ] ℂ, (∀ u : 𝒱, Λ u.val = H i u s) ∧ Ctv 𝔑 𝒱 Λ := by
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend ((LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ H i)
  have h1 : ∀ u : 𝒱, Λ u.val = H i u s := fun u => by
    have := LinearMap.congr_fun hΛ u
    simpa using this
  obtain ⟨N, C, hC⟩ := hH.ct i ‖s‖
  exact ⟨Λ, h1, N, C, fun v hv B hB => by rw [h1 ⟨v, hv⟩]; exact hC ⟨v, hv⟩ B hB s le_rfl⟩

theorem H_cont (hR : SmoothVectorSpace R 𝒱 𝔑) (hH : IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H) {e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜} (he : Continuous e) (v : X) (hv : v ∈ 𝒱) (i : ℤ) (s : ℂ) :
    Continuous fun x => H i ⟨R (e x) v, hR.tr v hv _⟩ s := by
  obtain ⟨Λ, h1, h2⟩ := ext_fn μ hH i s
  have := (continuous_of_smoothAt_id (hR.smoothAtAndDerivativeEq Λ h2 v hv).1).comp he
  refine this.congr fun x => ?_
  exact h1 ⟨R (e x) v, hR.tr v hv _⟩

theorem hyp (hR : SmoothVectorSpace R 𝒱 𝔑) (hH : IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H) {e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜} {w : GL (Fin (1 + l)) 𝕜 → ℂ} (W : IsIntegrableWeight μ e w)
    (v : X) (hv : v ∈ 𝒱) (i : ℤ) (s₀ : ℂ) : ∃ g r, Hyp (lam μ) w (fun x s => H i ⟨R (e x) v, hR.tr v hv _⟩ s) g s₀ r := by
  obtain ⟨N, C, hC⟩ := hH.ct i (‖s₀‖ + 1)
  obtain ⟨K, M, hK⟩ := hR.ng N
  obtain ⟨B, hB⟩ := hR.nb v hv N
  refine ⟨fun x => C * K * B * bn (e x) ^ M, 1, fun x => hH.en i _, fun s => (H_cont μ hR hH W.ce v hv i s).aestronglyMeasurable, W.wm μ, fun x s hs => ?_, W.ib μ _ M, one_pos⟩
  have h1 : ‖s‖ ≤ ‖s₀‖ + 1 := by
    calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
      _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h2 := hC ⟨R (e x) v, hR.tr v hv _⟩ _ (hK v hv B (e x) (bn (e x)) (groupNorm_ge_one _) (Bn_bn_self _) hB) s h1
  calc _ ≤ _ := h2
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerMellinFubini
