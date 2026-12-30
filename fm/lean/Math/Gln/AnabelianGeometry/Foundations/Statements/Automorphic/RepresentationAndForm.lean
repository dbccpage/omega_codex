import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.Congruence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClassReduction
set_option linter.unusedVariables false
noncomputable section
namespace PadicSections.G.AutomorphicCongruenceStatements
open Classical NumberField Finset
open scoped commutatorElement
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring)
open CompatibleSystemConstruction (FinitePrime₆ IntegralParamQuaternionAlgebra dm IsTotallyDefinite IsDefiniteRamifiedExactlyAt₂ IsUnitActionWithContent GoodPrimeSet IsGoodPrimeAway SatisfiesHeckeRecursion HasBoundedForms ListsSphereCarriers IsEigenvalueFamily₂)
open NarrowClassReduction (NearEisensteinFamily HasGaloisRepresentation₂ NearEisensteinOnVertices P0)
variable (l : ℕ) [Fact l.Prime]
def SystemsHaveRepAndForm : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W → PrimeExponentGaloisCohomology.AreMaximalAwayFromPrime l W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → ∃ (a b : 𝓞 (Fx W)) (N₀ h : ℕ) (y : _), IsTotallyDefinite a b ∧ N₀ ≠ 0 ∧ 2 * a * b ∣ (N₀ : 𝓞 (Fx W)) ∧ NearEisensteinFamily l W j St h y ∧
    ∀ k i, k ≠ 0 → HasGaloisRepresentation₂ l W j St (y k i) ∧ ∀ N : ℕ, N ≠ 0 → N₀ ∣ N → QuaternionEmbeddingHasseTheta.IsQuaternionFormSystem W a b N k (cut N (y k i))
def ModularityOfRepAndForm : Prop := l ≠ 2 → SystemsHaveRepAndForm l → ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)),
  PadicProModularity.IsEisensteinTraceRep l W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), PrimeExponentGaloisCohomology.RealCyclicPrimeChain W W' ∧ IsDefiniteQuaternionModular l W W' r
def RepAndFormOfParts : Prop := CompatibleSystemConstruction.QuaternionAlgebraExists₂ → CompatibleSystemConstruction.UnitActionAtSplitPrimes → NearEisensteinOnVertices l → QuaternionDoubleCosetProperty → D1 → CompatibleSystemConstruction.G2 l → SystemsHaveRepAndForm l
theorem PZ_of_PY_of_NX (h : ModularityOfRepAndForm l) (g : CompatibleSystemConstruction.G2 l → SystemsHaveRepAndForm l) : QuaternionicProModularityTheorem l := fun hl h2 => h hl (g h2)
end PadicSections.G.AutomorphicCongruenceStatements
