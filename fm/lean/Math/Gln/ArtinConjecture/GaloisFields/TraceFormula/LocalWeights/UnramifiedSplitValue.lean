import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalWeights.EulerFactorBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalWeights.Scaling
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitLocalValueScaling ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces

theorem ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoBd_holds : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.RhoBd := ArtinGaloisProofs.SplitLocalValueScaling.rhoBd_holds

theorem ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.splitDistributionUnramifiedOfPieces_holds : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.SplitDistributionUnramifiedOfPieces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.SplitDistributionUnramifiedOfPieces
  intro h1 h2 h3 h4 h5 m
  obtain ⟨C, hC, hCb⟩ := h4 (m + 1)
  refine ⟨C, hC, ?_⟩
  intro F k _ _ _ _ _ G Q t hd hc
  obtain ⟨A, hA⟩ := h5 m F k G Q t hd hc
  refine ⟨A, Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 1, h1 m F k G Q t hd hc, rfl, ?_⟩
  intro c Φ hc0 hΦ φ σ₁ ⟨v, hv0, hvK⟩ hLoc
  refine ⟨h2 k (m + 1) Q.w φ σ₁ hLoc, ?_⟩
  intro σ₂ hdual
  obtain ⟨α, hαS, hαb⟩ := h3 k (m + 1) Q.w φ σ₁ v hv0 hvK hLoc
  obtain ⟨him, hlo, hhi⟩ := hCb (Q.x.q : ℝ) α (q_ge_two Q.w) hαS.1 hαb
  have hρ : rhoP (Q.x.q : ℝ) α = (((rhoP (Q.x.q : ℝ) α).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨hB, hU⟩ := hA φ σ₁ σ₂ v α hv0 hLoc hdual hαS
  refine ⟨(rhoP (Q.x.q : ℝ) α).re, hlo, hhi, ?_, ?_⟩
  · rw [besselValue_iff_of_eq_mul_on_det_shell Q c hc0 Φ _ hΦ]
    have : c * A * (((rhoP (Q.x.q : ℝ) α).re : ℝ) : ℂ) / c = A * rhoP (Q.x.q : ℝ) α := by
      rw [← hρ]; field_simp
    rw [this]; exact hB
  · intro b hb
    have h := hU (b / c) ((besselValue_iff_of_eq_mul_on_det_shell Q c hc0 Φ _ hΦ σ₁ σ₂ b).1 hb)
    rw [← hρ, mul_assoc, ← h]; field_simp
