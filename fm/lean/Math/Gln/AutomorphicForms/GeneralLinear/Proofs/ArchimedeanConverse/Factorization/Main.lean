import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem main : WhittakerFactorsAlongLowerBlock → WhittakerFactorsAtOneRealPlace → WhittakerProductOverRealPlaces → FactorisableVectorOfFactorisation → FactorisableWhittakerVectorExists := by
  intro hP h1 hA hB k _ _ _ _ A m S a β Φ₀ hg hS hU hΦ
  obtain ⟨M, ω, r, Θ₁, ai, hM, hC, hne, hE⟩ := hP k A m S a β Φ₀ hg hΦ
  have h0 : ∀ u ∉ S, (0 : ℂ) ∉ a u := fun u hu => (hΦ.1.sat u hu).2
  obtain ⟨M', Θ, hM', hC', hne', hF⟩ := h1 k A m S M a β ω r Θ₁ ai hg hS hU h0 hM hC hne hE
  obtain ⟨r', κ, w, hf, hk, hw⟩ := hA k A (m + 1) S M' a β ω r Θ hC' hne' hF
  obtain ⟨w', Θ', h, h'⟩ := hB k A m S M' a β ω r r' κ w Θ hM' h0 hC' hf hk hw
  exact ⟨M', κ, w', Θ', h, h'⟩

end GeneralLinearForms.Proofs₂.ConverseFactorization
