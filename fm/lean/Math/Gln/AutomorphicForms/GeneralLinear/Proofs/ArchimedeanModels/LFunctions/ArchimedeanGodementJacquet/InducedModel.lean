import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.DerivativeVanishing

open Complex MeasureTheory Set Polynomial Filter Matrix
open scoped Classical Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalisation
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

theorem main : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → St_quo → WhittakerZetaEntireContinuation → WhittakerZetaHolomorphyHalfPlane → DualWhittakerZetaHolomorphyHalfPlane → ReducedZetaEntirePrincipalSeries := by
  intro hfm hquo hW hA hB 𝕜 _ _ _ μ n ν L q l l' hSD hν hL hq hl hl' hfac W hWT hGG hU hU'
  obtain ⟨σ, hσ⟩ := hW 𝕜 μ n (GL (Fin n) 𝕜) (MonoidHom.id _) L W hSD hGG
  obtain ⟨ε1, h1, hA1⟩ := hA 𝕜 μ n ν W hSD hν hWT hU
  obtain ⟨ε2, h2, hB1⟩ := hB 𝕜 μ n ν W hSD hν hWT hU'
  obtain ⟨R, hR⟩ := right q hq
  refine ⟨max σ R, fun Ψ g => ?_⟩
  obtain ⟨E, hE, e1, e2⟩ := hσ Ψ g
  obtain ⟨Ψ', hΨ, -⟩ := hfm 𝕜 μ hSD n Ψ
  have hΨ' : (Ψ' : Mx n 𝕜 → ℂ) = MatrixFourierTransform₂ μ Ψ := funext hΨ
  obtain ⟨E', hE', he⟩ := pure hquo q hq E (fun s => l s * GodementJacquetIntegralLeft μ (MonoidHom.id _) W Ψ (0, s) g)
    (fun s => l' s * GodementJacquetIntegralRight μ (MonoidHom.id _) W Ψ' (0, s) g) (1 / 2 - ε1 / 2) (1 / 2 + ε2 / 2) σ (by linarith) hE
    (hl.differentiableOn.mul (hA1 Ψ g)) (hl'.differentiableOn.mul (hB1 Ψ' g))
    (fun s hs => by rw [← e1 s hs, (hfac s).1, mul_assoc])
    (fun s hs => by rw [← e2 s hs, (hfac s).2, mul_assoc, hΨ'])
  refine ⟨E', hE', fun s hs => ?_⟩
  have h3 := he s
  rw [← e1 s (lt_of_le_of_lt (le_max_left _ _) hs), (hfac s).1, mul_assoc] at h3
  exact mul_left_cancel₀ (hR s (lt_of_le_of_lt (le_max_right _ _) hs)) h3

end GeneralLinearForms.Proofs₂.GodementJacquetLocalisation
