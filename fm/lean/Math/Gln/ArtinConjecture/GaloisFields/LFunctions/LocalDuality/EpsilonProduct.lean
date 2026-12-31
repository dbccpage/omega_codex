import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalDuality.TwoFunctionalEquations
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace

theorem ArtinGalois.ZZ.epsDualN_holds : ArtinGalois.ZZ.EpsDualN := by
  unfold ArtinGalois.ZZ.EpsDualN
  intro hLent hgj a ε r hL x D n σ V' ω Φ hn hg hV hω hΦ s
  obtain ⟨-, -, -, ⟨hllc, hck, -, -⟩, -⟩ := hLent
  obtain ⟨-, -, -, hd, -⟩ := hck
  obtain ⟨τ, ⟨B, hB, hinv⟩, hW⟩ := (hd x).1 n σ
  have hτ : τ.Generic := ArtinGaloisProofs.MatrixDoubleTransform.tilde_gen hg fun ψ hc hne W hWm => (hW ψ hc hne W hWm).1
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (x.G n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  let L : ArtinGalois.AutZ.LL := ⟨a, ε, r, hL⟩
  have H : ArtinGaloisProofs.LaurentPolynomialValue.Hyp L x n σ τ B μ Φ := ⟨hllc, hgj, hn, hg, hμ, hB, hinv, hΦ⟩
  have h := ArtinGaloisProofs.MatrixDoubleTransform.eps_mul H hτ hd D hω s
  rwa [(ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts (ArtinGaloisProofs.LocalParameterResInd.dual_uniq H.dual hV) Φ).2] at h
