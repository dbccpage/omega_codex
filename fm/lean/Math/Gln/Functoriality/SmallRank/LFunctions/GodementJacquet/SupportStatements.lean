import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.NonvanishingStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.E5
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.SphericalWhittaker
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
def IntegralCosetSumBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ → ∃ u : Pl K → ℝ, Summable u ∧
  ∀ v (X : ℂ), ‖X‖ = qv v ^ (-σ) → Summable (fun i : HermiteFormIndex n v => ‖X ^ dgr i‖) ∧ ∑' i : HermiteFormIndex n v, ‖X ^ dgr i‖ ≤ 1 + u v
def HatSupp : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) (ω : (Fv K v)ˣ →* ℂˣ) (m : ℕ), 1 ≤ m → Continuous ω →
  Continuous (localMatrixFourierTransform v (DetCharCongruenceIndicator (n := n) v ω m)) ∧ ∃ R : ℝ, ∀ y, localMatrixFourierTransform v (DetCharCongruenceIndicator (n := n) v ω m) y ≠ 0 → ∀ a b, ‖y a b‖ ≤ R
def IndTw : Prop := ∀ (K : Type) [Field K] [NumberField K] (c η : Hecke K) e u l z, (∀ x, η.χ (x, 1) = 1) →
  Ind c.cusp e u l z → Ind (c.hmul η).cusp e u l z
def TwistedJPSSLocalFactorData : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (ω : Hecke k) (S : Finset (Pl k))
  (α : Pl k → Fin n → ℂ), 0 < n → π.Unitary →
  (∀ v ∉ S, HeckeM (π.loc v) (α v) ∧ (∀ u : (Fv k v)ˣ, ‖(u : Fv k v)‖ = 1 → ω.loc v u = 1) ∧ Unram v (psi v)) →
  (∀ v ∈ S, ∀ (ρ' : Rp (GLv (Fin 1) v)) P Pd ε, IsIsomorphicRep ρ' (twC (triv _) ((ω.loc v).comp GeneralLinearGroup.det)) →
    HasPairLAndEpsilonFactors (π.loc v) ρ' (psi v) P Pd ε → P = 1 ∧ Pd = 1 ∧ ∃ c : ℂ, ∀ s, ε s = c * (qv v : ℂ) ^ (-(((n : ℤ) *
      (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * s))) →
  ∃ P Pd ε, AreFiniteLocalFactors π ω.cusp P Pd ε ∧ (∀ v ∉ S, P v = rankinSelbergEulerPolynomial (α v) (fun _ : Fin 1 => (ω.loc v (unif v) : ℂ)) ∧
    Pd v = rankinSelbergEulerPolynomial (α v)⁻¹ (fun _ : Fin 1 => (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ)) ∧ ε v = 1) ∧
    ∀ v ∈ S, P v = 1 ∧ Pd v = 1 ∧ ∃ c : ℂ, ∀ s, ε v s = c * (qv v : ℂ) ^ (-(((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * s))
end RankinSelbergTheory.E5
