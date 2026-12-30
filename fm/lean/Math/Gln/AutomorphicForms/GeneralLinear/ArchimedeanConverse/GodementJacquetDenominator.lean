import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def OddTwistGodementJacquetOrder : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (a : Multiset (ℤ × ℂ)) T η κ (f g : Form k) τ L L₂ q l l' q₂ l₂ l₂', (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) →
  IsOddCharacterWithParameters T η κ → IsArchimedeanParameterList volume A η (fun _ => [(1, 0)]) → Eigen f → IsTwistAlmostEverywhere κ f g → IsArchimedeanParameterList volume A f L → IsArchimedeanParameterList volume A g L₂ → Red ℝ (L τ) q l l' → Red ℝ (L₂ τ) q₂ l₂ l₂' → IsSignSymmetricList a → pR a = (L τ : Multiset CharacterEntry).map Prod.snd →
  ∀ s, analyticOrderAt (fun s => l s * l₂ s) s ≤ pc a s
def GodementJacquetDenominatorsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) T η κ (τ : k →+* ℂ),
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ ∧ ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, (jA A τ : GL (Fin n) ℝ →* G k n) = infinitePlaceEmbedding _ e) → ArchimedeanParameterAssignment P →
  (∀ f L, Eigen f → IsArchimedeanParameterList volume A f L → pR (P f τ) = (L τ : Multiset CharacterEntry).map Prod.snd) → IsOddCharacterWithParameters T η κ → IsArchimedeanParameterList volume A η (fun _ => [(1, 0)]) → ∃ Lf : Form k → ℂ → ℂ, (∀ f, Differentiable ℂ (Lf f)) ∧ (∀ f g, Same f g → Lf f = Lf g) ∧
    (∀ f : Form k, Pure f → ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, ∀ Ψ ∈ PolynomialGaussianFunctions f.n, Ent volume (infinitePlaceEmbedding _ e) Ψ f.φ (Lf f)) ∧
    ∀ f g, Eigen f → IsTwistAlmostEverywhere κ f g → ∀ s, analyticOrderAt (fun s => Lf f s * Lf g s) s ≤ pc (P f τ) s

end GeneralLinearForms.ArchimedeanConverse
