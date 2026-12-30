import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.PowerSeries
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.UniformContinuation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Level
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
noncomputable section
open ArtinGalois.EllipticWhittakerLocal in
theorem ArtinGalois.EllipticWhittakerLocal.xS3contU_holds : ArtinGalois.EllipticWhittakerLocal.SplitContinuationOfGaugeBound := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitContinuationOfGaugeBound
  intro F k _ _ _ _ _ hg G m r' hodd hr Q hD hDy
  have hq : (1 : ℝ) ≤ (Q.x.q : ℝ) ^ (2 * (r' + 1)) := one_le_pow₀ (ArtinGaloisProofs.EntryBoundsBallVolumes.one_lt_q Q.x).le
  obtain ⟨C', h⟩ := ArtinGaloisProofs.EntryBoundsBallVolumes.series_of_gauge (n := m + 1) (r := r' + 1) Q (by omega) (Fin.last r') rfl _ hq
  refine ⟨C', fun ω Φ hΦ σ₁ σ₂ g₁ g₂ e₁ e₂ W₁ hW₁ W₂ hW₂ => ?_⟩
  have hc : Continuous Q.D.ψ := Q.D.cont
  have hne : Q.D.ψ ≠ 1 := Q.D.ne
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := hc.comp continuous_neg
  have hne' : (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) ≠ 1 := fun e => hne (inv_eq_one.1 e)
  exact h ω Φ hΦ W₁ W₂ (hg _ Q.D _ σ₁ _ hc' hne' g₁ e₁ W₁ hW₁) (hg _ Q.D _ σ₂ _ hc hne g₂ e₂ W₂ hW₂)
    (ArtinGalois.EllipticWhittakerLocal.whittakerGaugeClaim_holds Q.x Q.D _ σ₁ _ hc' hne' W₁ hW₁).2 (ArtinGaloisProofs.EntryBoundsBallVolumes.norm_whittaker_unitriangular_mul hW₁)
