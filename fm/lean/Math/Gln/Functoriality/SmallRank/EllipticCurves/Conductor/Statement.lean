import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeilConductorRealExponents
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity
abbrev nP {k : Fld} [NumberField k] (v : Pl k) : ℤ := WeilDeligneTheory.nPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v))
def HasEpsilonExponent₂ {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (m : ℝ) : Prop :=
  ∃ c : ℂ, ∀ s, WeilDeligneTheory.epsPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v)) (Cusp.par (ptV k v) π) s =
    c * ((ptV k v).q : ℂ) ^ (-((m : ℂ) * s))
def EpsilonExponentFunctionalEquation : Prop := (∀ (k : Fld) [NumberField k],
    ∏ᶠ v : Pl k, ((ptV k v).q : ℝ) ^ (nP v : ℝ) = |(discr k : ℝ)|) ∧
  ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π : Cusp k (Fin 2)) (m : Pl k → ℝ), QuaternionJacquetLanglands.IsWeightTwo π →
    π.IsCC (Hecke.one k) → (∀ v, HasEpsilonExponent₂ π v (m v)) → (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
        Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s
def Match {k : Fld} [NumberField k] (W : WeierstrassCurve k) (π : Cusp k (Fin 2)) : Prop :=
  QuaternionJacquetLanglands.IsWeightTwo π ∧ π.IsCC (Hecke.one k) ∧ ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v
def EpsilonExponentSemistable : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
  (π : Cusp k (Fin 2)), Match W π → ∀ v, (Good W v → HasEpsilonExponent₂ π v (2 * nP v)) ∧
    ((minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) → HasEpsilonExponent₂ π v (1 + 2 * nP v))
def EpsilonExponentPotMultiplicative : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
  (π : Cusp k (Fin 2)), Match W π → ∀ v, ¬ IsJIntegralAt₂ W v →
    (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) → (2 : 𝓞 k) ∉ v.asIdeal → HasEpsilonExponent₂ π v (2 + 2 * nP v)
def EpsilonExponentPotGood : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
  (π : Cusp k (Fin 2)), Match W π → ∀ v, IsJIntegralAt₂ W v →
    (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) → (6 : 𝓞 k) ∉ v.asIdeal → HasEpsilonExponent₂ π v (2 + 2 * nP v)
def HasseWeilConductorAssembly : Prop := ModularityTotallyRealSubfields → EpsilonExponentFunctionalEquation → LocalFactorIntegralJ → LocalFactorNonIntegralJ → CentralCharacterFromSatake → GoodModelsExist → GTr → RamanujanSelberg.Tr → RamanujanSelberg.Mod → RamanujanSelberg.UnramifiedParameterSatakeMatch → ModularityAndHasseBound →
  EpsilonExponentSemistable → EpsilonExponentPotMultiplicative → EpsilonExponentPotGood → HasseWeilConductorAwaySix
end TotallyRealModularity
