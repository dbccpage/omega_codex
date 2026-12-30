import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctionalDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

def UnipotentSubgroupsCompact : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ), (∀ r : ℤ, ∃ J : Subgroup (GL (Fin n) (v.adicCompletion k)), IsNr v r J ∧ IsCompact (J : Set (GL (Fin n) (v.adicCompletion k)))) ∧
  ∀ t : v.adicCompletion k, ‖t‖ ≤ 1 → ∃ U : Subgroup (GL (Fin n) (v.adicCompletion k)), IsUnipotentCongruenceSubgroup v t U ∧ IsCompact (U : Set (GL (Fin n) (v.adicCompletion k)))
def St_nrP : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i : ℕ) (r : ℤ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] J ν J' ν', IsNr (n := i + 1) v r J → IsHaarProbabilityOn J ν → IsNr (n := i) v r J' → IsHaarProbabilityOn J' ν' → ∃ V : ℝ, 0 < V ∧ ∀ θ : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ, Continuous θ →
  ∫ y, θ y ∂ν = V⁻¹ * ∫ y', (∫ x : Blk (i + 1) 1 → v.adicCompletion k, (if ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) then θ (uni x * ((wb i 1)⁻¹ * bl y' 1 * wb i 1)) else 0) ∂Measure.pi fun _ => μ) ∂ν'
def TwistedUnipotentMeanFiniteSum : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t : v.adicCompletion k) (J : Subgroup (GL (Fin n) (v.adicCompletion k))) ν, c ≠ 0 → t ≠ 0 → (∀ y ∈ J, Uni y) → IsCompact (J : Set (GL (Fin n) (v.adicCompletion k))) → IsHaarProbabilityOn J ν →
  ∃ e : GL (Fin n) (v.adicCompletion k) →₀ ℂ, NP v c e ∧ (∀ y ∈ e.support, y ∈ J) ∧ ∀ θ, HasLevelAlong v (MonoidHom.id _) t θ → eN v c ν θ = act e θ
def TwistedMeanSupport : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t : v.adicCompletion k), c ≠ 0 → t ≠ 0 → ∃ r₀ : ℤ, ∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν → ∀ (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), Ind χ F → HasLevelAlong v (MonoidHom.id _) t F →
  ∀ g, eN v c ν F g ≠ 0 → InC v J g
def WhittakerFunctionalExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t : v.adicCompletion k), c ≠ 0 → t ≠ 0 → ∃ r₀ : ℤ, ∀ (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), Ind χ F → HasLevelAlong v (MonoidHom.id _) t F →
  ∃ ℓ : ℂ, (∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν → (q v : ℂ) ^ (r * dN n) * eN v c ν F (wl n) = ℓ) ∧ (ℓ = 0 → ∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν → eN v c ν F = 0)
def WhittakerFunctionalUniqueLinear : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (F F' : GL (Fin n) (v.adicCompletion k) → ℂ) (ℓ ℓ' a : ℂ), Continuous F → Continuous F' → IsLam v c F ℓ → (IsLam v c F ℓ' → ℓ = ℓ') ∧ (IsLam v c F' ℓ' → IsLam v c (a • F + F') (a * ℓ + ℓ')) ∧
  ∀ y : GL (Fin n) (v.adicCompletion k), Uni y → IsLam v c (fun x => F (x * y)) (psN v c y * ℓ)
def St_e0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (U : Subgroup (GL (Fin n) (v.adicCompletion k))), ChM v χ → (∀ y ∈ U, Uni y) → (∃ F, (∀ g, F g ≠ 0 → InC v (U : Set (GL (Fin n) (v.adicCompletion k))) g) ∧ Ind χ F ∧ ∀ y ∈ U, F (wl n * y) = 1) ∧
  (∀ F F', OpenCellSection v χ U F → OpenCellSection v χ U F' → F = F') ∧ ∀ t₁ : v.adicCompletion k, t₁ ≠ 0 → ‖t₁‖ < 1 → IsTrivialOnOneUnits v t₁ χ → IsUnipotentCongruenceSubgroup v t₁ U → ∀ F, OpenCellSection v χ U F → HasLevelAlong v (MonoidHom.id _) t₁ F
def CellVectorWhittakerLaurent : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t₁ : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ), c ≠ 0 → t₁ ≠ 0 → ‖t₁‖ < 1 → IsTrivialOnOneUnits v t₁ (fun i t => ξ i t) → (∀ β ∈ Tor n, ∀ g, IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (Wbt v c t₁ ξ β g)) ∧ ∀ g : GL (Fin n) (v.adicCompletion k), LPf fun β => Wbt v c t₁ ξ β g
def PrincipalSeriesLevelGeneration : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t₁ : v.adicCompletion k) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t₁ ≠ 0 → ‖t₁‖ < 1 → ChM v χ → IsTrivialOnOneUnits v t₁ χ → Ind χ F → HasLevelAlong v (MonoidHom.id _) t₁ F → ∃ μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ, F = act μ (E0 v t₁ χ)
def GenerationByOpenCellTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t₁ : v.adicCompletion k) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) U (F : GL (Fin n) (v.adicCompletion k) → ℂ), t₁ ≠ 0 → ‖t₁‖ < 1 → ChM v χ → IsTrivialOnOneUnits v t₁ χ → OpenCellSection v χ U F → ∃ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, E0 v t₁ χ = act m F

end GeneralLinearForms.LocalZetaFunction
