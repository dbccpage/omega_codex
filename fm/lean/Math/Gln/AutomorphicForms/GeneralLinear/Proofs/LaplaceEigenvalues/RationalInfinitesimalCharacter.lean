import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions

open NumberField RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalInfinitesimalCharacter
open GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

theorem main : ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.St_sd → EigenformVectorInfinitesimalCharacter → RationalEigenformInfinitesimalCharacter := by
  intro har hsd hE _ τ e f M hEi hMd hlev hs
  obtain ⟨A, hA⟩ := har ℚ
  obtain ⟨⟨μ, hμ⟩, _⟩ := hsd
  have hj : (jA A τ : GL (Fin f.n) ℝ →* G ℚ f.n) = infinitePlaceEmbedding _ e := (hA f.n τ).2 e
  have hCl : InCuspidalClass f f.φ := ⟨f.cusp, hEi.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, M, hMd, hlev⟩
  rw [← hj] at hs ⊢
  exact hE ℚ ℝ μ _ A f τ hμ hEi f.φ hCl hs

end GeneralLinearForms.Proofs₂.RationalInfinitesimalCharacter
