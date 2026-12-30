import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def pL (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => iL 𝕜 (x.1, s + x.2)).prod
def reducedGammaFactorProd (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => iR 𝕜 (x.1, s + x.2)).prod
def Red (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (q : ℂ[X]) (l l' : ℂ → ℂ) : Prop := q ≠ 0 ∧ ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l ∧ ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips l' ∧
  (∀ s, pL 𝕜 L s = q.eval s * l s ∧ reducedGammaFactorProd 𝕜 L s = q.eval s * l' s) ∧ ∀ s, ¬ (l s = 0 ∧ l' s = 0)
def IsTwistAlmostEverywhere {k : Type} [Field k] [NumberField k] (κ : Pl k → ℂ) (f g : Form k) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (· * κ v))

def UnitaryHaarProbabilityExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (n : ℕ), ∃ ν : Measure (GL (Fin n) 𝕜), NuK ν
def St_quo : Prop := ∀ f g : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ g → (∀ s, analyticOrderAt g s ≠ ⊤) → (∀ s, analyticOrderAt g s ≤ analyticOrderAt f s) →
  ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ (∀ s, f s = u s * g s) ∧ ∀ s, analyticOrderAt f s = analyticOrderAt u s + analyticOrderAt g s
def ReducedGammaFactorZeros₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν → ∀ (L : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ) q l l',
  L.length = n → W ≠ 0 → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) L W → Red 𝕜 L q l l' → (IsWeightedSquareIntegrable μ ν W → ∀ s : ℂ, 1 / 2 ≤ s.re → l s ≠ 0) ∧ (IsWeightedSquareIntegrable μ ν (fun g => W (wl n * transposeInverse₃ g)) → ∀ s : ℂ, s.re ≤ 1 / 2 → l' s ≠ 0)
def St_rat : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (L L' : List CharacterEntry), w ≠ 0 →
  GG μ j L w → GG μ j L' w → ∀ s, pL 𝕜 L s * reducedGammaFactorProd 𝕜 L' s = pL 𝕜 L' s * reducedGammaFactorProd 𝕜 L s
def SymmetricListPoleCountBound : Prop := ∀ (a : Multiset (ℤ × ℂ)) (s : ℂ), IsSignSymmetricList a → ((pR a).filter fun p => ∃ j : ℕ, s + p = -j).card ≤ pc a s + ((pR a).filter fun p => ∃ j : ℕ, s + p = 1 + j).card
def St_two : Prop := ∀ (L : Multiset CharacterEntry) (s : ℂ), analyticOrderAt (fun s => pL ℝ L s * pL ℝ (L.map (· + (1, 0))) s) s = ((L.map Prod.snd).filter fun p => ∃ j : ℕ, s + p = -j).card ∧
  analyticOrderAt (fun s => reducedGammaFactorProd ℝ L s * reducedGammaFactorProd ℝ (L.map (· + (1, 0))) s) s = ((L.map Prod.snd).filter fun p => ∃ j : ℕ, s + p = 1 + j).card
def ReducedGammaFactorZeros : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) τ L q l l', Eigen f → IsArchimedeanParameterList volume A f L → Red ℝ (L τ) q l l' →
  (∀ s : ℂ, 1 / 2 ≤ s.re → l s ≠ 0) ∧ ∀ s : ℂ, s.re ≤ 1 / 2 → l' s ≠ 0
def ReducedFactorOrdersDependOnClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f g : Form k) τ L L₂ q l l' q₂ l₂ l₂', Eigen f → Same f g → IsArchimedeanParameterList volume A f L → IsArchimedeanParameterList volume A g L₂ →
  Red ℝ (L τ) q l l' → Red ℝ (L₂ τ) q₂ l₂ l₂' → ∀ s, analyticOrderAt l s = analyticOrderAt l₂ s

end GeneralLinearForms.ArchimedeanConverse
