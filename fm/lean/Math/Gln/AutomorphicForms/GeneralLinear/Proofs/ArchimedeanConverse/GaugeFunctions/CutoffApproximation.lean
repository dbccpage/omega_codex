import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeCutoffApproximation
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

theorem cutoff_of_le₂ {m : ℕ} {ε' ε : ℝ} (h : ε' ≤ ε) {a : GL (Fin m) ℝ → ℂ} (ha : Cta ε' a) : Cta ε a := by
  obtain ⟨c1, c2, c3, c4⟩ := ha
  refine ⟨c1, c2, c3, fun x hx => ?_⟩
  obtain ⟨u, σ, t, h1, h2, h3⟩ := c4 x hx
  exact ⟨u, σ, t, h1, fun i j => (h2 i j).trans h, h3⟩

theorem main : ArchimedeanConverse.BumpMeansNonzero → RealPlaceWhittakerKernels → FactorisableVectorConvolution → FactorisableVectorCutoff := by
  intro hapx hkerD hcvA k _ _ _ _ A m S M a β κ w Θ τ ε hA hΘ hn hε
  obtain ⟨r, ⟨C, hC⟩, hcv⟩ := hcvA k A (m + 1) S M a β κ w Θ hA hΘ
  have hw := hΘ.2.2.2.2.2.2.2.2.2 τ
  obtain ⟨⟨hWT, -⟩, ω, hω⟩ := hw.1
  obtain ⟨ε', h0, hle, hb⟩ := hapx (m + 1) (w τ) ε hWT.1 hn hε
  obtain ⟨b, κ₁, a₁, bm, b0, bs, bi, b1, κm, κi, hCta, hK⟩ := hkerD m 1 r ε' (Or.inl rfl) h0
  obtain ⟨k1, k2, k3⟩ := hK (w τ) C ω hWT.1 (by simpa using hWT.2.1) (hC τ) hω
  have hAG := (hcv τ κ₁ κm κi (by simpa using k2) (k3 _ hw.2)).1
  refine ⟨cvR (w τ) κ₁, cJ A τ κ₁ Θ, a₁, GeneralLinearIntegral volume fun x => w τ x * b x, hAG, cutoff_of_le₂ hle (by simpa using hCta), hb b bm b0 bs bi b1, fun h => ?_⟩
  rw [k1 h, mul_comm]

end GeneralLinearForms.Proofs₂.GaugeCutoffApproximation
