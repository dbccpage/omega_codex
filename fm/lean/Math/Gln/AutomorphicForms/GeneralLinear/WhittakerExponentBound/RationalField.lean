import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality
import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def GodementJacquetForDirichletTwists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (M : ℕ) (T : Finset (Pl k)) (β : Sys k) o, DeepCharacters.IsPlacesOverModulus M T → v ∉ T → Par f (insert v T) β → HasRationalZetaIntegral v f o →
  ∃ (P Q : ℂ[X]) (A B : ℂ → ℂ) (j₀ : ℕ), P ≠ 0 ∧ Q ≠ 0 ∧ (∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) ∧
    ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ → ∃ Z c b σ, GJi v (insert v T) β (DeepCharacters.dc χ) (DeepCharacters.dc χ v) P Q A B Z c b σ
def GodementJacquetTwistsIsobaric : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (M : ℕ) (T : Finset (Pl k)) (Y : RealIsobaricSum k) (a' : Sys k) (o' : Fin Y.r → ℂ → ℤ), DeepCharacters.IsPlacesOverModulus M T → v ∉ T →
  (∀ u ∉ insert v T, Y.HasIsobaricSatakeParameters u (a' u)) → (∀ i, HasRationalZetaIntegral v (Y.f i) (o' i)) → ∃ (Pg Qg : ℂ[X]) (A B : ℂ → ℂ) (j₀ : ℕ), Pg ≠ 0 ∧ Qg ≠ 0 ∧
    (∀ z ≠ 0, ∑ i, o' i (z * (q v ^ Y.x i : ℝ)) = (Qg.rootMultiplicity z⁻¹ : ℤ) - Pg.rootMultiplicity z⁻¹) ∧
    ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ → ∃ Z c b σ, GJi v (insert v T) a' (DeepCharacters.dc χ) (DeepCharacters.dc χ v) Pg Qg A B Z c b σ
structure RamifiedQuadraticExtension (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (v : Pl k) (w : Pl K) (p : ℕ) (δ : K) : Prop where
  deg : Module.finrank k K = 2
  pr : p.Prime
  sq : δ ^ 2 = algebraMap k K ((p : 𝓞 k) : k)
  ns : ¬ IsSquare (((p : 𝓞 k) : k))
  pv : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal ↔ u = v
  nv : Ideal.absNorm v.asIdeal = p
  un : ∀ w' : Pl K, w'.under (𝓞 k) = v ↔ w' = w
  nw : Ideal.absNorm w.asIdeal = p
def SqrtPrimeExtensionExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (v : Pl k), Module.finrank ℚ k = 1 → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K) (w : Pl K) (p : ℕ) (δ : K),
  IsUnramifiedAtInfinitePlaces k K ∧ RamifiedQuadraticExtension k K v w p δ
def St_pS : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (v : Pl k) (w : Pl K) (p : ℕ) (δ : K) (Bk : Finset (Pl k)) (BK : Finset (Pl K)), RamifiedQuadraticExtension k K v w p δ →
  ∃ (M : ℕ) (T : Finset (Pl k)) (T' : Finset (Pl K)), DeepCharacters.IsPlacesOverModulus M T ∧ DeepCharacters.IsPlacesOverModulus M T' ∧ p.Coprime M ∧ v ∉ T ∧ w ∉ T' ∧ Bk ⊆ insert v T ∧ BK ⊆ insert w T' ∧ Over (insert v T) (insert w T') ∧
    ∀ u : Pl k, 2 * (p : 𝓞 k) ∈ u.asIdeal → u ∈ insert v T
def CharacterValuesInfinite : Prop := ∀ M p j₀ : ℕ, 2 ≤ M → 2 ≤ p → p.Coprime M → {ζ : ℂ | ∃ j ≥ j₀, ∃ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ ∧ ζ = χ p}.Infinite ∧
  ∀ (j : ℕ) (χ : DirichletCharacter ℂ (M ^ (2 * j))), ‖χ p‖ = 1
def QuadraticLiftEulerProductDescent : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (κ : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl K)) (β : Sys k) (e : Pl k → ℂ) (s L : ℂ), QuadLaw K κ S → Over S S' →
  LR S' (res K β) (characterBaseChange K e) s L → LR S (dbl β κ) e s L
def QuadraticLiftPoleOrders : Prop := ∀ (k K : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] [Field K] [NumberField K] [IsTotallyReal K] [AdeleTopologyProperties K] [Algebra k K] (v : Pl k) (w : Pl K) (p : ℕ) (δ : K) (M : ℕ) (T : Finset (Pl k)) (T' : Finset (Pl K))
  (f f' : Form k) (Y : RealIsobaricSum K) (β : Sys k) (κ : Pl k → ℂ) o o₁ (o' : Fin Y.r → ℂ → ℤ), RamifiedQuadraticExtension k K v w p δ → DeepCharacters.IsPlacesOverModulus M T → DeepCharacters.IsPlacesOverModulus M T' → p.Coprime M → v ∉ T → w ∉ T' → Over (insert v T) (insert w T') → QuadLaw K κ (insert v T) →
  Par f (insert v T) β → Par f' (insert v T) (tw β κ) → (∀ w' ∉ insert w T', Y.HasIsobaricSatakeParameters w' (res K β w')) → HasRationalZetaIntegral v f o → HasRationalZetaIntegral v f' o₁ → (∀ i, HasRationalZetaIntegral w (Y.f i) (o' i)) →
  ∀ z ≠ 0, ∑ i, o' i (z * (q w ^ Y.x i : ℝ)) = o z + o₁ z
def ExponentHeightBoundDegreeOne : Prop := LiftsAndProducts → ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k), Module.finrank ℚ k = 1 → ∀ (f : Form k) (δ : ℝ) α, Bdd f δ → Ray v f α → ht v α ≤ δ
def St_t10 : Prop := LiftsAndProducts → ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (δ : ℝ) α, Bdd f δ → Ray v f α → ht v α ≤ δ

end GeneralLinearForms.WhittakerExponentBound
