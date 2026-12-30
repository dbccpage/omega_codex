import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ComplexPlaces

section
variable {k : Type} [Field k] [NumberField k]
def archimedeanTypeCharacter (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (x : EE k) : ℂ :=
  (∏ w, (cz w x / ‖cz w x‖) ^ n w) * exp (I * (∑ w, t w * w.mult * Real.log ‖cz w x‖ : ℝ))
def HasInfinityType₃ (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (χ : (Ad k)ˣ →* ℂ) : Prop := ∀ a : (Ad k)ˣ, (∀ v, pv v a.val = 1) → χ a = archimedeanTypeCharacter n t (pinf a.val)
def Val (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (κ : Pl k → ℂ) : Prop := ∀ (v : Pl k) (γ : 𝓞 k) (j : ℕ), Ideal.span {γ} = v.asIdeal ^ j →
  κ v ^ j * archimedeanTypeCharacter n t (mixedEmbedding k (γ : k)) = 1
end

def UnramifiedCharacterOfInfinityType : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ), (∀ u : (𝓞 k)ˣ, archimedeanTypeCharacter n t (mixedEmbedding k ((u : 𝓞 k) : k)) = 1) →
  ∃ (χ : (Ad k)ˣ →* ℂ) (κ : Pl k → ℂ), IsChar χ ∧ HasInfinityType₃ n t χ ∧ (∀ v, IsUnramifiedWithValueAt χ v (κ v)) ∧ Val n t κ
def UnramifiedCharacterNormCompatibility : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] n t n' t' (κ : Pl k → ℂ) (κ' : Pl K → ℂ),
  (∀ y : K, y ≠ 0 → archimedeanTypeCharacter n' t' (mixedEmbedding K y) = archimedeanTypeCharacter n t (mixedEmbedding k (Algebra.norm k y))) → Val n t κ → Val n' t' κ' → ∃ h : ℕ, 0 < h ∧ ∀ w, κ' w ^ h = characterBaseChange K κ w ^ h

end GeneralLinearForms.ProductsFromTransfers
