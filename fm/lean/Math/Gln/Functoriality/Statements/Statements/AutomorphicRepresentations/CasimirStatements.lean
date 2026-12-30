import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin ipK PairsWithCuspidal elementaryLieDerivative)
def IsCasimirFinite {K : Type} [Field K] [NumberField K] {n : ℕ} (φ : Fa K n) : Prop := ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧
  φ ∈ U ∧ (∀ ψ ∈ U, RankinSelbergTheory.Sm ψ) ∧ AtI fun _ _ j => ∀ ψ ∈ U, (∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ)) ∈ U
def O1z : Prop := All fun K _ _ n => ∀ V : Submodule ℂ (Fa K n), IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, RankinSelbergTheory.Sm φ) → ∀ φ ∈ V, IsCapelliFinite φ → ∀ x : ℝ,
  IsCasimirFinite (mulFn (fun g => (abI (adelicDet g) : ℂ) ^ (x : ℂ)) φ)
def O1a : Prop := All fun K _ _ n => ∀ W V : Submodule ℂ (Fa K n), IsRep W V → (∀ φ ∈ V, IsCuspidalFunction φ) →
  ∃ W' V' om, IsRep W' V' ∧ (∀ φ ∈ V', IsCuspidalFunction φ) ∧ HasHeckeCentralCharacter V' om ∧ IsAdelicSubquotientIso W V W' V'
def O1b : Prop := All fun K _ _ n => ∀ (V : Submodule ℂ (Fa K n)) μ D, IsPeterssonData μ D → IsAdelicLieCompactSubmodule V → (∀ φ ∈ V, IsModerateCuspFunction φ ∧ Fin' φ) → HasUnitaryCentralCharacter V →
  ∀ φ ∈ V, IsCasimirFinite φ → {π : Cusp K (Fin n) | PairsWithCuspidal φ π μ D ∧ ∃ ψ ∈ π.fin, ipK μ D φ ψ ≠ 0}.Finite
def O1c : Prop := O1z → O1b → All fun K _ _ n => ∀ (W V : Submodule ℂ (Fa K n)) om, IsRep W V → (∀ φ ∈ V, IsCuspidalFunction φ) → HasHeckeCentralCharacter V om →
  ∃ π : Cusp K (Fin n), IsAdelicSubquotientIso W V ⊥ (fin π)
def O1d : Prop := O1a → O1z → O1b → O1c → SubCusp
def TLa : Prop := WeilDeligneDictionary.Checks → SatLink
def TLb : Prop := InfLink
def TLt : Prop := AutomorphicHypotheses → Models → CuspidalModelLifting → RamanujanAlmostSquareIntegrableOfBounded →
  (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : UC k) (v : RamanujanSelberg.Pl k), RamanujanSelberg.CasselmanExponentBound₂ (π.1.2.loc v) → SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) →
  CyclicBaseChange.V.ArchimedeanTemperedConverse → TemperedIffBoundedParameter
def TLu : Prop := JacquetShalikaIsobaricUniqueness
def TRq : Prop := LocUnique → (∀ (K : Type) [Field K] [NumberField K] n (ρ : Rep K n) τ a b, ρ.RecAt τ a → ρ.RecAt τ b →
  Nonempty (a.Equiv b)) → RecUnique
end AutomorphicRepComparison
