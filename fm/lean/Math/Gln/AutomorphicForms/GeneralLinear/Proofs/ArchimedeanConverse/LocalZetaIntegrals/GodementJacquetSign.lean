import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.HalfPlaneIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSign
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse

theorem main : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → ArchimedeanModels.WhittakerZetaEntireContinuation → ArchimedeanModels.WhittakerZetaHolomorphyHalfPlane → ArchimedeanModels.DualWhittakerZetaHolomorphyHalfPlane → CompactSupportZetaIntegralsEntire → ZetaIntegralsNonvanishingTestFunction → ReducedGammaFactorZeros₂ := by
  intro hfm hW hA hB hzE hzN 𝕜 _ _ _ μ hμ n ν hν L W q l l' _ hW0 hWT hGG hRed
  obtain ⟨hq, hl, hl', hfac, hno⟩ := hRed
  obtain ⟨σ, hσ⟩ := hW 𝕜 μ n _ (MonoidHom.id _) L W hμ hGG
  have hc : Continuous W := hWT.1
  refine ⟨fun hUn s₀ hs₀ h0 => ?_, fun hUn s₀ hs₀ h0 => ?_⟩
  · obtain ⟨ε, hε, hZL⟩ := hA 𝕜 μ n ν W hμ hν hWT hUn
    obtain ⟨β, hβc, hβ⟩ := (hzN 𝕜 μ n W s₀ hμ.1 hc hW0).2
    obtain ⟨Ψ1, _, f1⟩ := hfm 𝕜 μ hμ n β
    obtain ⟨Ψ2, e2, _⟩ := hfm 𝕜 μ hμ n Ψ1
    obtain ⟨Ψ3, _, f3⟩ := hfm 𝕜 μ hμ n Ψ2
    have eF : MatrixFourierTransform₂ μ Ψ3 = β := funext fun x => by rw [f3, e2, f1, neg_neg]
    obtain ⟨E, hE, hE1, hE2⟩ := hσ Ψ3 1
    rw [eF] at hE2
    have key := right (a := 1 / 2 - ε / 2) hq hl.1 hl'.1 hE (hZL Ψ3 1) (hzE 𝕜 μ n W β 1 hμ.1 hc hβc).2
      (fun s hs => by rw [← (hfac s).1]; exact hE1 s hs) (fun s hs => by rw [← (hfac s).2]; exact hE2 s hs) s₀ (by linarith)
    rw [h0, zero_mul] at key
    exact hno s₀ ⟨h0, (mul_eq_zero.1 key.symm).resolve_right hβ⟩
  · obtain ⟨ε, hε, hZR⟩ := hB 𝕜 μ n ν W hμ hν hWT hUn
    obtain ⟨Ψ, hΨc, hΨ⟩ := (hzN 𝕜 μ n W s₀ hμ.1 hc hW0).1
    obtain ⟨Ψ', e', _⟩ := hfm 𝕜 μ hμ n Ψ
    have eF : MatrixFourierTransform₂ μ Ψ = Ψ' := funext fun y => (e' y).symm
    obtain ⟨E, hE, hE1, hE2⟩ := hσ Ψ 1
    rw [eF] at hE2
    have key := left (a := 1 / 2 + ε / 2) hq hl.1 hl'.1 hE (hzE 𝕜 μ n W Ψ 1 hμ.1 hc hΨc).1 (hZR Ψ' 1)
      (fun s hs => by rw [← (hfac s).1]; exact hE1 s hs) (fun s hs => by rw [← (hfac s).2]; exact hE2 s hs) s₀ (by linarith)
    rw [h0, zero_mul] at key
    exact hno s₀ ⟨(mul_eq_zero.1 key).resolve_right hΨ, h0⟩

end GeneralLinearForms.Proofs₂.GodementJacquetSign
