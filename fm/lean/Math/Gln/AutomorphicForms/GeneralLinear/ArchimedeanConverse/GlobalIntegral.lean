import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

def IntegralOverOneUnipotentClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ), NuK ν → IsModulus₂ Set.univ M → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (t : Fin m → (Ad k)ˣ) (κ : G k m) (C : ℂ) (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (F : G k m → ℂ),
  (∀ i, pinf (t i).val = 1) → Near Set.univ 0 1 κ → Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * (dg t * κ) * σ) →
  (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * (dg t * κ) * σ) = C * ∏ i, Ψ i (A.gI i x)) → (∀ i, Measurable (Ψ i) ∧ INi μ ν (Ψ i)) →
  Integrable F (qm k m 0) ∧ ∫ g, F g ∂qm k m 0 = C * (c₀ * Real.exp (-∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i))) * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i)

def SupportInFinitelyManyUnipotentClasses : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) (c : k) (a₁ : G k m → ℂ) (M : (Ad k)ˣ), IsWhittakerTypeWeight S c a₁ → IsModulus₂ S M →
  ∃ (N : ℕ) (t : Fin N → Fin m → (Ad k)ˣ) (κ : Fin N → G k m), (∀ j i, pinf (t j i).val = 1) ∧ (∀ j, Near Set.univ 0 1 (κ j)) ∧
    ∀ z : G k m, glInfiniteComponent z = 1 → a₁ z ≠ 0 → (∀ u ∉ S, NK u z) → ∃ (j : Fin N) (y σ : G k m), Uni y ∧ glInfiniteComponent y = 1 ∧ Near Set.univ 0 M σ ∧ z = y * (dg (t j) * κ j) * σ

def RestrictedIntegralExponentialSum : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (c : ℤ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k)
    (κ' : G k m → ℂ) (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ), 0 < m → (c = 1 ∨ c = -1) → (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → IsWhittakerTypeWeight S (c : k) a₁ →
  ∃ z : ℂ → ℂ, IsFiniteExponentialSum z ∧ ∀ (v : G k m → ℂ) W' w (s : ℂ), Continuous v → (∃ C, ∀ g, ‖v g‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v → Lev Set.univ M v → (∀ u ∉ S, ∀ x ∈ KO u m, ∀ g, v (g * finitePlaceEmbedding u x) = v g) → WhittakerFactorsAtInfinity A (-c) v κ' W' →
    (∀ τ, IsWhittakerTypeWithGauges ((-c : ℤ) : ℝ) (W' τ)) → (∀ τ, IsWhittakerModerateUnderCentre (c : ℝ) (w τ)) → IsGaugeDominated (rs (WhittakerProduct₂ w sh) a₁) → IsUnipotentEquivariant₃ (c : k) (rs (WhittakerProduct₂ w sh) a₁) → (∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s)) →
    ∫ h in {h | ∀ u ∉ S, NK u h}, rs (WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0 = z s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s

end GeneralLinearForms.ArchimedeanConverse
