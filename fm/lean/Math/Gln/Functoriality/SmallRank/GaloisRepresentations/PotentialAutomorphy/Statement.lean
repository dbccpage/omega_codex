import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Jac K0)
open DworkFamily.M (HasFrobeniusFixedEntries)
noncomputable section
namespace TotallyRealModularity.D
def ExistsCoprimeModulusOfOrder : Prop := ∀ p a M : ℕ, p.Prime → p ≠ 2 → 0 < a → 0 < M → ∃ N f, RankTwoDworkParameters N ∧ ¬ p ∣ N ∧ N.Coprime M ∧ a ∣ f ∧ Ord N p f
def CurveTrivialOrTracelessFrobenius : Prop := ∀ (N p q l : ℕ) [Fact p.Prime] [Fact l.Prime] jp jl (Jp : Jac p jp) (Jl : Jac l jl) (Fp : RankTwoDworkFamily N p jp Jp)
  (Fl : RankTwoDworkFamily N l jl Jl) Yp Yl (F : Fld) (ρb : Rep 2 (kl p)) (Z : GL (Fin 2) (kl p)) (S : Finset (Ideal Zb)), RankTwoDworkParameters N → p ≠ 2 →
  ¬ p ∣ N → ¬ l ∣ N → (∃ f, 0 < f ∧ q = p ^ f) → q ^ 2 < l → Mon Fp q Yp → Mon Fl l Yl → TR F → K0 N 2 (N - 1) ≤ F →
  IsOpenKernelHom (Gal F) ρb → (∀ g ∈ Gal F, HasFrobeniusFixedEntries q (Z⁻¹ * ρb g * Z) ∧ G.ek p g * (ρb g).val.det = 1) →
  (∀ P ∈ S, P.IsMaximal ∧ ∃ c ∈ Gal F, (c = 1 ∨ ((ρb c).val.trace = 0 ∧ (red (WeightZeroOneTwistedFibre Fp 0) c).val.trace = 0)) ∧
    ∀ σ ∈ loc F P, ∃ n : ℕ, ρb σ = ρb c ^ n ∧ red (WeightZeroOneTwistedFibre Fp 0) σ = red (WeightZeroOneTwistedFibre Fp 0) c ^ n) →
  ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') ρb (red (WeightZeroOneTwistedFibre Fp a)) ∧
    Iso (Gal F') (red (WeightZeroOneTwistedFibre Fl 0)) (red (WeightZeroOneTwistedFibre Fl a)) ∧
    ∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∀ O, IsValuationRingOf O (g • P) → O.valuation a < 1
def CurveTracelessFrobeniusImplication : Prop := MoretBaillyTheory.MoretBaillyTotallyReal → DworkFibreDeterminant → CurveTrivialOrTracelessFrobenius
def PotentialAutomorphyFqImplication : Prop := DworkFamily.DworkFamilyNonempty → ExistsCoprimeModulusOfOrder → DworkFamilyMonodromyStatement → DworkFibreDeterminant → CurveTrivialOrTracelessFrobenius → DworkFibreWeights → FermatFibreAutomorphicLargeImage → DworkChangeOfPrime → SplitAutomorphyLiftingStep → G.LgK → G.IntersectionSolubleTotallyReal → ChebotarevDegreeOne₂ → G.ResidualPotAutomorphyCyclotomicDegree 24 G.cT
end TotallyRealModularity.D
