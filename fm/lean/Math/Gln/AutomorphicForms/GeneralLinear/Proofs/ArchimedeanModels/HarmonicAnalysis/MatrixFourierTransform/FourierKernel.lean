import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.WeightedDomination

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {n : ℕ}

theorem IGc_sub_of_IGc (μ : Measure 𝕜) (F G : GL (Fin n) 𝕜 → ℂ) (h : IGc μ F) (h' : IGc μ G) : IGc μ fun x => F x - G x := by
  unfold IGc at *
  refine (h.sub h').congr (Eventually.of_forall fun x => ?_)
  simp only [ex0, Pi.sub_apply]
  split_ifs <;> ring

theorem detUnit_inv (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := map_inv GeneralLinearGroup.det x

theorem md_dt_inv_rpow (x : GL (Fin n) 𝕜) (ρ : ℝ) : md (dt x⁻¹).val ^ ρ = md (dt x).val ^ (-ρ) := by
  have h0 : 0 ≤ md (dt x).val := by unfold md; positivity
  rw [detUnit_inv, Real.rpow_neg h0, ← Real.inv_rpow h0]
  congr 1
  simp only [md, Units.val_inv_eq_inv_val, norm_inv, inv_pow]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanWhittakerIntegrals.St_gi → GroupIntegralInversionInvariant → St_fkG → KernelOperatorStatement := by
  intro hch hfm hgi higv hfkG k _ _ 𝕜 _ _ _ μ ι _ A n i kL kR hμ hL hR
  refine ⟨fun a Ψ => ?_, fun v hv ⟨C, hC⟩ => ?_⟩
  · obtain ⟨Ψ', hΨ, -⟩ := hfm 𝕜 μ hμ n Ψ
    have kd : ∀ κ : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity κ → IsRapidDecayAtZeroAndInfinity fun t => κ (a * t) := fun κ hκ => ((hch 𝕜).2.2.2.2.2.2.2 κ hκ).2.2.1 a
    have e2 : ∀ x : GL (Fin n) 𝕜, MatrixFourierTransform₂ μ Ψ x⁻¹.val * kR (a * dt x) * ((md (dt x).val ^ (-((n : ℝ) + 1) / 2) : ℝ) : ℂ) =
        Ψ' x⁻¹.val * kR (a * (dt x⁻¹)⁻¹) * ((md (dt x⁻¹).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) := fun x => by
      have h0 : Ψ' x⁻¹.val = MatrixFourierTransform₂ μ Ψ x⁻¹.val := hΨ _
      rw [h0, md_dt_inv_rpow, detUnit_inv, inv_inv, neg_div]
    refine ⟨?_, fun r => ?_⟩
    · unfold FunctionalEquationKernelDifference
      simp only [e2]
      refine (GodementJacquetCoefficients.wt_cont (hch 𝕜).2.1 Ψ _ (kd kL hL).1 _).sub ?_
      exact (GodementJacquetCoefficients.wt_cont (hch 𝕜).2.1 Ψ' (fun t => kR (a * t⁻¹)) (hR.1.comp (continuous_const.mul continuous_inv)) _).comp continuous_inv
    · obtain ⟨-, -, -, -, h1⟩ := hgi 𝕜 μ hμ.1 n _ (MonoidHom.id _) _ (WhittakerMellinFubini.moderateGrowth_entryNorm_pow r) (((n : ℝ) - 1) / 2) Ψ 1
      obtain ⟨-, -, -, -, h2⟩ := hgi 𝕜 μ hμ.1 n _ (MonoidHom.id _) _ (WhittakerMellinFubini.moderateGrowth_entryNorm_pow r) (((n : ℝ) + 1) / 2) Ψ' 1
      have a1 := (h1 _ (kd kL hL)).1
      have a2 := (higv 𝕜 μ n _ hμ.1).2.2 (h2 _ (kd kR hR)).2
      have := IGc_sub_of_IGc μ _ _ a1 a2
      refine (congrArg (IGc μ) (funext fun x => ?_)).mp this
      unfold FunctionalEquationKernelDifference
      rw [e2]
      simp only [one_mul, MonoidHom.id_apply, inv_inv]
      ring
  · have hLG : LG (jA A i) v := ⟨0, fun g => ⟨hv.comp (continuous_const.mul (GodementJacquetCoefficients.continuous_place_embedding A i)), C, fun x C' _ _ => by simpa using hC _⟩⟩
    exact hfkG 𝕜 μ n _ (jA A i) kL kR v hμ hL hR hLG

end GeneralLinearForms.Proofs₂.MatrixFourierKernel
