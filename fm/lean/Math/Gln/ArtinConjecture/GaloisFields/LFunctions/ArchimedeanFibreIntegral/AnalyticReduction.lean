import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.ShuffleIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z ArtinGaloisProofs.KernelOperatorEquivariance

def OperatorIntegrandIntegrable : Prop := DifferentialFormLemmas → EtaGr → GamInt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), ∃ r : ℝ,
  ∀ η, X.Closed false η → ∀ s : ℂ, r < s.re → ∀ x ∈ X.cone, ∀ a v, IntegrableOn (operatorIntegrand X η s x a v) X.cone

def FibreIntegralIsSmoothForm : Prop := DifferentialFormLemmas → EtaGr → GamInt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), ∃ r : ℝ,
  ∀ η, X.Closed false η → ∀ s : ℂ, r < s.re → ∃ A, X.Eqv false A ∧ X.IsKernelOperatorImage η s A

theorem integrableAndSmooth_of_integrable_of_isForm (h1 : OperatorIntegrandIntegrable) (h2 : FibreIntegralIsSmoothForm) : DifferentialFormLemmas → EtaGr → GamInt → FibreIntegralIntegrableAndSmooth := by
  intro hT hE hG K _ _ N X
  obtain ⟨r1, hr1⟩ := h1 hT hE hG K N X
  obtain ⟨r2, hr2⟩ := h2 hT hE hG K N X
  refine ⟨max r1 r2, fun η hη s hs => ⟨hr1 η hη s (lt_of_le_of_lt (le_max_left _ _) hs),
    hr2 η hη s (lt_of_le_of_lt (le_max_right _ _) hs)⟩⟩

theorem kernelIntegralPropertyOfGrowth_of (h1 : OperatorIntegrandIntegrable) (h2 : FibreIntegralIsSmoothForm) : ArtinGalois.Z.KernelIntegralPropertyOfGrowth := by
  unfold ArtinGalois.Z.KernelIntegralPropertyOfGrowth
  intro hT hE hG
  exact fibre_integral_of_integrable_of_shuffle (integrableAndSmooth_of_integrable_of_isForm h1 h2 hT hE hG) shP

end ArtinGaloisProofs.KernelIntegralOmega
