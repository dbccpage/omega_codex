import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def OvP {k : Type} [Field k] [NumberField k] (p : ℕ) (V : Finset (Pl k)) (fd : Pl k → ℕ) : Prop := p.Prime ∧ (∀ u, u ∈ V ↔ (p : 𝓞 k) ∈ u.asIdeal) ∧ ∀ u ∈ V, 0 < fd u ∧ Ideal.absNorm u.asIdeal = p ^ fd u
def GJp {k : Type} [Field k] [NumberField k] (p : ℕ) (S' : Finset (Pl k)) (a' : Sys k) (e : Pl k → ℂ) (ζ : ℂ) (Pg Qg : ℂ[X]) (A B Z : ℂ → ℂ) (c b : ℂ) (σ : ℝ) : Prop :=
  Differentiable ℂ Z ∧ Z ≠ 0 ∧ c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, LR S' a' e s L ∧ LR S' (iv a') (fun u => (e u)⁻¹) s L' ∧
    Qg.eval (ζ * (p : ℂ) ^ (-s)) * Z s = Pg.eval (ζ * (p : ℂ) ^ (-s)) * A s * L ∧ Z (1 - s) = c * exp (b * s) * B s * L'
def GodementJacquetFunctionalEquationAtP : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (p M : ℕ) (V T : Finset (Pl k)) (fd : Pl k → ℕ) (Y : RealIsobaricSum k) (a' : Sys k) (o : Fin Y.r → Pl k → ℂ → ℤ), OvP p V fd → DeepCharacters.IsPlacesOverModulus M T → p.Coprime M →
  (∀ u ∉ V ∪ T, Y.HasIsobaricSatakeParameters u (a' u)) → (∀ i, ∀ u ∈ V, HasRationalZetaIntegral u (Y.f i) (o i u)) → ∃ (Pg Qg : ℂ[X]) (A B : ℂ → ℂ) (j₀ : ℕ), Pg ≠ 0 ∧ Qg ≠ 0 ∧
    (∀ z ≠ 0, ∑ i, ∑ u ∈ V, o i u (z ^ fd u * (q u ^ Y.x i : ℝ)) = (Qg.rootMultiplicity z⁻¹ : ℤ) - Pg.rootMultiplicity z⁻¹) ∧
    ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ → ∃ Z c b σ, GJp p (V ∪ T) a' (DeepCharacters.dc χ) (χ p) Pg Qg A B Z c b σ

end GeneralLinearForms.WhittakerExponentBound
