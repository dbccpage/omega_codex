import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeFunctionConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : RealPlaceWhittakerKernels → FactorisableVectorConvolution → FactorisableVectorRealTranslate := by
  intro hker hA k _ _ _ _ A m S M a β κ w Θ τ x₀ hg h
  obtain ⟨r, ⟨C, hC⟩, H⟩ := hA k A (m + 1) S M a β κ w Θ hg h
  obtain ⟨b, κ₁, a', -, -, -, -, -, κm, κi, -, K⟩ := hker m 1 r 1 (Or.inl rfl) one_pos
  obtain ⟨⟨⟨⟨c1, c2, -⟩, -⟩, ω₁, c4⟩, c5⟩ := h.2.2.2.2.2.2.2.2.2 τ
  obtain ⟨-, H2, H3⟩ := K (w τ) C ω₁ c1 (by rw [Int.cast_one]; exact c2) (hC τ) c4
  rw [Int.cast_one] at H2
  exact (H τ κ₁ κm κi H2 (H3 _ c5)).2 x₀

end GeneralLinearForms.Proofs₂.GaugeFunctionConvolution
