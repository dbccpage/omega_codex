import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.LocalSchurLemma
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LinearityWithLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan GeneralLinearForms.Proofs₂.LocalSchurLemma GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem exists_product_of_minors_eq_zero {X Y : Type} (A : X → Y → ℂ) (h : ∀ x₁ x₂ y₁ y₂, A x₁ y₁ * A x₂ y₂ = A x₁ y₂ * A x₂ y₁) : ∃ (w : X → ℂ) (κ : Y → ℂ), ∀ x y, A x y = w x * κ y := by
  by_cases h0 : ∀ x y, A x y = 0
  · exact ⟨0, 0, fun x y => by simp [h0]⟩
  · push Not at h0
    obtain ⟨x₀, y₀, hne⟩ := h0
    refine ⟨fun x => A x y₀ / A x₀ y₀, fun y => A x₀ y, fun x y => ?_⟩
    have := h x x₀ y y₀
    field_simp
    linear_combination this

theorem actTwo {H : Type} [Group H] (α β : ℂ) (g₁ g₂ : H) (F : H → ℂ) : WhittakerRays.act (Finsupp.single g₁ α + Finsupp.single g₂ β) F = α • (fun g => F (g * g₁)) + β • fun g => F (g * g₂) := by
  funext g
  rw [act_eq_linearCombination, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]; rfl

theorem act_mem_translateSpan (S : Finset (Pl k)) (φ x : G k n → ℂ) (hx : x ∈ spn S φ) (μ : G k n →₀ ℂ) (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) : WhittakerRays.act μ x ∈ spn S φ := by
  have : WhittakerRays.act μ x = ∑ y ∈ μ.support, μ y • fun g => x (g * y) := by
    funext g; unfold WhittakerRays.act; rw [Finsupp.sum, Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (translate_mem_translateSpan S φ x y (hμ y hy) hx)

theorem actLin {H : Type} [Group H] (μ : H →₀ ℂ) (α β : ℂ) (F F' : H → ℂ) : WhittakerRays.act μ (α • F + β • F') = α • WhittakerRays.act μ F + β • WhittakerRays.act μ F' := by
  funext g
  simp only [WhittakerRays.act, Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization
