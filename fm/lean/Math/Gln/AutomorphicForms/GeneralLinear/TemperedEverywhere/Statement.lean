import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement
import Gln.AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement
import Gln.AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.TemperedEverywhere
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def DistinctOnUnits {k : Type} [Field k] [NumberField k] (u : Pl k) (m : ℕ) (ξ : ℕ → (u.adicCompletion k)ˣ →* ℂˣ) : Prop := ∀ a < m, ∀ b < m, a ≠ b → ∃ x : (u.adicCompletion k)ˣ, ‖x.val‖ = 1 ∧ ξ a x ≠ ξ b x
def St_xi : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)), ∃ u ∉ T, ∃ ϖ ξ, Unif u ϖ ∧ IwahoriForms.IsUnitaryCharactersOfLevel u ϖ.val ξ ∧ DistinctOnUnits u m ξ
def IwahoriTypeHasExponent : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) ϖ ξ (f : Form k), Unif u ϖ → IwahoriForms.IsUnitaryCharactersOfLevel u ϖ.val ξ → DistinctOnUnits u f.n ξ → InCuspidalClass f f.φ → IwahoriForms.IwX u ϖ.val ξ f.φ →
  ∃ α, HasDiagonalCharacterExponents u f 1 ξ α ∧ ∀ z ∈ α, ‖z‖ = 1
def FlatTypesOfWeakProducts : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ), WPr k → WhittakerExponentBound.T1F k → HasIwahoriTypePlaces k m
def ExponentBoundOfHeckeEigenvalueBound : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ v : Pl k, FirstUEigenvalueBound v) → WhittakerExponentBound.T1F k
def ExponentBoundOfWeakInduction : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K → WhittakerExponentBound.T1F k → WhittakerExponentBound.T1F K
def UnitModuliPassAlongExtensions : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], (WeakInduction k K → (∀ n, TemperedAlmostEverywhereInRank k n) → ∀ n, TemperedAlmostEverywhereInRank K n) ∧ (WeakBaseChange k K → (∀ n, TemperedAlmostEverywhereInRank K n) → ∀ n, TemperedAlmostEverywhereInRank k n)
def TemperedAtInfinitePlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) τ (f : Form k), P.Inf → P.InfinitesimalCharacterCompatible τ → HalfIntegralAtInfinity k → HasIwahoriTypePlaces k (f.n - 1) → f.IsTemperedAtAlmostAllPlaces → ∃ ψ, InCuspidalClass f ψ ∧ HasAlmostSquareIntegrableCoefficient P.j ψ
def ClassTemperedAlmostEverywhere {k : Type} [Field k] [NumberField k] (f : Form k) : Prop := ∀ g : Form k, g.n = f.n → Eigen g → (∀ᶠ v in cofinite, ∀ a, Sat v f.φ a → Sat v g.φ a) → g.IsTemperedAtAlmostAllPlaces
def St_core : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], WPr k → Rb k 0 → HalfIntegralAtInfinity k → ∀ f : Form k, HasIwahoriTypePlaces k (f.n - 1) → ClassTemperedAlmostEverywhere f → f.Tempered
def St_ev : Prop := ∀ (k : Type) [Field k] [NumberField k], WPr k → WhittakerExponentBound.T1F k → HalfIntegralAtInfinity k → TemperedOfAlmostEverywhereTempered k
def St_EvI : Prop := LastEvI
def St_EvA : Prop := LastEvA

end GeneralLinearForms.TemperedEverywhere
