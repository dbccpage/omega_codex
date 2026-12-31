import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

open Polynomial
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

def eK (ν : Measure (GL (Fin n) 𝕜)) (j : GL (Fin n) 𝕜 →* H) (ε : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) : ℂ := ∫ o, ε o * h (g * j o) ∂ν
def Rb [MeasurableSpace 𝕜] (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) : ℂ := GeneralLinearIntegral μ fun x => F x * h (g * j x)
def qR [MeasurableSpace 𝕜] (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (q : ℂ[X]) (F : GL (Fin n) 𝕜 → ℂ) (h : H → ℂ) (g : H) : ℂ := ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * ((Rb μ j F)^[m] h) g

def St_rk : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (𝒮 : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)), NuK ν → FiniteDimensional ℂ 𝒮 → (∀ θ ∈ 𝒮, Continuous θ) →
  (∀ θ ∈ 𝒮, ∀ o, IsUnitaryGL o → ∃ θ' ∈ 𝒮, ∀ o', IsUnitaryGL o' → θ' o' = θ (o * o')) → ∃ ε : GL (Fin n) 𝕜 → ℂ, Continuous ε ∧ (∀ θ ∈ 𝒮, ∀ o', IsUnitaryGL o' → θ o' = ∫ o, ε o * θ (o' * o) ∂ν) ∧
    ∀ φ : GL (Fin n) 𝕜 → ℂ, Continuous φ → ∃ θ ∈ 𝒮, ∀ o', IsUnitaryGL o' → ∫ o, ε o * φ (o' * o) ∂ν = θ o'
def PrincipalSeriesIsotypicAnnihilator : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (L : List CharacterEntry) (𝒮 : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (ε : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → NuK ν → L.length = n → FiniteDimensional ℂ 𝒮 → Continuous ε →
  (∀ φ : GL (Fin n) 𝕜 → ℂ, Continuous φ → ∃ θ ∈ 𝒮, ∀ o', IsUnitaryGL o' → ∫ o, ε o * φ (o' * o) ∂ν = θ o') → ∃ (β : Mx n 𝕜 → ℝ) (q : ℂ[X]), IsSymmetricBumpKernel β ∧ (∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) ∧ q.eval 0 ≠ 0 ∧
    ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ g, qR μ (MonoidHom.id _) q (fun x => (β x.val : ℂ)) (eK ν (MonoidHom.id _) ε φ) g = 0
def BumpCompositionIsKernelOperator : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (β β' : Mx n 𝕜 → ℝ) (q : ℂ[X]) (ε : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → NuK ν → IsSymmetricBumpKernel β → IsSymmetricBumpKernel β' → Continuous ε → ∃ F : GL (Fin n) 𝕜 → ℂ, IsRapidlyIntegrableKernel μ F ∧
  ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g, Rb μ j F h g = Rb μ j (fun x => (β' x.val : ℂ)) (qR μ j q (fun x => (β x.val : ℂ)) (eK ν j ε h)) g
def AnnihilatorOfPrincipalSeriesKillsClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (c : ℤ) (L : ι → List CharacterEntry) (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ), IsSelfDualMeasure μ → (c = 1 ∨ c = -1) → IsClosedInvariantFormSpace f M 𝒰 → HasPrincipalSeriesWhittakerModel μ A c L 𝒰 → (∀ i, (L i).length = f.n) → IsRapidlyIntegrableKernel μ F →
  (∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (L i), ∀ g, Rb μ (MonoidHom.id _) F φ g = 0) → ∀ v, InCuspidalClass f v → ∀ g, cJ μ A i F v g = 0
def St_adF : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (β : ι → Mx f.n 𝕜 → ℝ) (q : ι → ℂ[X]),
  μ.IsAddHaarMeasure → (∀ i, IsSymmetricBumpKernel (β i) ∧ (q i).eval 0 ≠ 0) → ∀ 𝒴 : Submodule ℂ (G k f.n → ℂ), (∀ v ∈ 𝒴, (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v ∧ ∀ i g, qR μ (jA A i) (q i) (fun x => (β i x.val : ℂ)) v g = 0) → FiniteDimensional ℂ 𝒴
def WhittakerZetaEntireContinuation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ), IsSelfDualMeasure μ → GG μ j L w → ∃ σ : ℝ, ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H), ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
  (∀ s : ℂ, σ < s.re → ((L : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod * GodementJacquetIntegralLeft μ j w Ψ (0, s) g = E s) ∧ ∀ s : ℂ, s.re < -σ → ((L : Multiset CharacterEntry).map fun x => iR 𝕜 (x.1, s + x.2)).prod * GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) (0, s) g = E s
def ReducedZetaEntirePrincipalSeries : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (L : List CharacterEntry) (q : ℂ[X]) (l l' : ℂ → ℂ), IsSelfDualMeasure μ → NuK ν → L.length = n → q ≠ 0 → Differentiable ℂ l → Differentiable ℂ l' →
  (∀ s, ((L : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod = q.eval s * l s ∧ ((L : Multiset CharacterEntry).map fun x => iR 𝕜 (x.1, s + x.2)).prod = q.eval s * l' s) → ∀ W : GL (Fin n) 𝕜 → ℂ, IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) L W →
  IsWeightedSquareIntegrable μ ν W → IsWeightedSquareIntegrable μ ν (fun g => W (wl n * transposeInverse₃ g)) → ∃ σ : ℝ, ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) g, ∃ E' : ℂ → ℂ, Differentiable ℂ E' ∧ ∀ s : ℂ, σ < s.re → l s * GodementJacquetIntegralLeft μ (MonoidHom.id _) W Ψ (0, s) g = E' s
def ReducedZetaEntireCuspForms : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (L : ι → List CharacterEntry) (i : ι) (q : ℂ[X]) (l l' : ℂ → ℂ), IsSelfDualMeasure μ → IsArchimedeanParameterList μ A f L → q ≠ 0 → Differentiable ℂ l → Differentiable ℂ l' →
  (∀ s, ((L i : Multiset CharacterEntry).map fun x => iL 𝕜 (x.1, s + x.2)).prod = q.eval s * l s ∧ ((L i : Multiset CharacterEntry).map fun x => iR 𝕜 (x.1, s + x.2)).prod = q.eval s * l' s) → (∀ s, ¬ (l s = 0 ∧ l' s = 0)) →
  ∀ v, InCuspidalClass f v → ∃ σ : ℝ, ∀ (Ψ : 𝓢(Mx f.n 𝕜, ℂ)) g, ∃ E' : ℂ → ℂ, Differentiable ℂ E' ∧ ∀ s : ℂ, σ < s.re → l s * GodementJacquetIntegralLeft μ (jA A i) v Ψ (0, s) g = E' s

end GeneralLinearForms.ArchimedeanModels
