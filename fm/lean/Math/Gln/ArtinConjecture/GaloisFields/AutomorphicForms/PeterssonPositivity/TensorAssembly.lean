import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.ArchimedeanFactors
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.MeanTestArchimedean

theorem tAsm : ArtinGalois.AutomorphicHeckeAnalysis.ArchimedeanFactorTransitivity.ArchimedeanFactorsAssembly := by
  intro h2 h3 hH k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hN S hW i' τ' φ' Wi Wf' s' e' z' m' f' i τ Wf m
  obtain ⟨φ₁, Wf₁, s₁, e₁, z₁, m₁, f₁⟩ := h3 hH k k' L K hS T gc hB g n O hn κ Tw hN S hW i' τ' φ' Wi Wf' s' e' z' m' f' i τ
  exact h2 hH k k' L K hS T gc hB g n O hn κ Tw hN S hW i τ φ₁ Wi Wf₁ Wf s₁ e₁ z₁ m₁ f₁ m

end ArtinGaloisProofs.MeanTestArchimedean
