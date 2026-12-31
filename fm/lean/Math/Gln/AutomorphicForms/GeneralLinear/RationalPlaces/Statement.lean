import Gln.AutomorphicForms.GeneralLinear.InducedParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealQuadraticExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory Polynomial
open scoped Classical ComplexConjugate NumberTheorySymbols

noncomputable section
namespace GeneralLinearForms.RationalPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.FunctionalEquationLevel

def RationalPlacesAndJacobiSymbol : Prop := ∃ e : Nat.Primes ≃ Pl ℚ, ∀ p, Ideal.absNorm (e p).asIdeal = p ∧ ∀ n : ℕ, ((n : 𝓞 ℚ) ∈ (e p).asIdeal ↔ (p : ℕ) ∣ n) ∧ ((p : ℕ) ≠ 2 → quadraticSymbolNat n (e p) = J(n | p))

end GeneralLinearForms.RationalPlaces
