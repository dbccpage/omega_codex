import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.Twisted (ArchFamily ArchUnique AsaiPoles)
open GeneralLinearForms.GoodFieldModel (GoodField IsRecAt LocalAt)

def IsMotivicAt {K : Type} [Field K] [NumberField K] (j : ℕ) (a : Sys K) : Prop := ∃ (Y : RealIsobaricSum K) (L : (K →+* ℂ) → Multiset ℂ) (T : Multiset ℝ),
  Has Y a ∧ (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (L τ) ∧ OfWeight j (L τ)) ∧ (∀ᶠ v in cofinite, lr a v = a v) ∧ Whole a (∑ τ, L τ) T ∧ ∀ R : Family, IsRecAt K R →
    (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), (Automorphic.IsChar Y.rank fun g : CompletionLanglandsSubgroup t => R t a g) ∧ ∀ v, PlaceOf t v → HasArtinLFactor t v (R t a) (lr a v)) ∧
    (∀ᶠ v in cofinite, ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v → ∀ g ∈ CompletionLanglandsSubgroup t, ∀ n : ℕ, QuaternionForms.WeilGroup.deg g.1 = primeDegreeK v * n → R t a g = FunctorialLifts₂.ps n (a v)) ∧
    ∃ c : Pl K →₀ ℝ, 0 ≤ c ∧ (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → c v = EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (R t a) (lr a v)) ∧
      ∃ μ ε, Artin.Match (∑ τ, L τ) μ ∧ ∀ μ' N ε', EpsilonFactors₂.HasFunctionalEquation q (lr a) μ' N ε' ↔ μ' = μ ∧ N = |(discr K : ℝ)| ^ Y.rank * (c.prod fun v x => q v ^ x) ∧ ε' = ε

structure AllFields : Prop where
  unramified : Main.NoPremise ∧ ST.JoinTwo
  group : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
    (ι : QuaternionForms.WeilReal →ₜ* Z.carrier), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N ι
  unique : ArchUnique
  asai : AsaiPoles
  varieties : VarietiesAreParameters ∧ VarietiesAreAlgebraic ∧ AllVarieties HasCompletion ∧ HodgeFactors ∧ EpsilonFactors₂.JoinSign ∧ ST.JoinLawVarieties ∧
    ∀ (K : Type) [Field K] [NumberField K], AllVarietiesOver K HasCompletion ∧ ST.JoinLawAt K

section
variable (K : Type) [Field K] [NumberField K]
structure GlobalAt : Prop where
  systems : LocalRootRules K
  ramanujan : Main.Everywhere K ∧ Main.SelbergClass ℚ K
  riemann : Standard K ∧ CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K
  products : WPr K ∧ InfinitesimalCharactersAdd K
  transfers : C1 ℚ K ∧ BaseChangeExists ℚ K
  covers : (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
    (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
    (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ Link.Corollaries K
  functoriality : ExactLifts K ∧ LiftsAtInfinity K
  grandRiemann : Grand K ∧ CompletedRiemannHypothesisLifts K
  satoTate : ST.AllRanks K ∧ ST.Exponents K
  artinType : ArtinIrreducible K ∧ ∀ (f : Form K) S a, Par f S a → (∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate f.n 0)) → LanglandsGroupStatements.IsArtin a f.n

structure ParameterFreeClauses : Prop where
  poles : PolesOfSums K
  completions : ZerosOfCompletions K ∧ FiniteOrder K
  product [RankinSelbergDefinitions.AdeleTopologyProperties K] : EpsilonFactors₂.Local K ∧ EpsilonFactors₂.Iwahori K ∧ EpsilonFactors₂.Product K
  level [RankinSelbergDefinitions.AdeleTopologyProperties K] : LevelBound K
  roots : IsTotallyReal K → EigenvaluesOfU K
  automorphic : AllVarietiesAt K IsAutomorphic ∧ EachDegree K IsOfWeight
  reciprocity : Reciprocity.Weak K ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, Reciprocity.Bijection K j

structure AddedAt : Prop where
  transfers (E : Type) [Field E] [NumberField E] [Algebra K E] : GoodField E → (WeakInduction K E ∧ WeakBaseChange K E) ∧ C1 K E ∧ BaseChangeExists K E
  claims : ModelCorollaries.Statement.Claims K
  artin : PolesOfArtin K ∧ RootsOfArtin K
  conductors [RankinSelbergDefinitions.AdeleTopologyProperties K] : ∀ R : Family, IsRecAt K R → IntegralConductor K R
  motivic : EachDegree K IsMotivicAt
end

def EndGlobal : Prop := AllFields ∧ (Main.Laplace ∧ ZeroCharacter ∧ LeastEigenvalue) ∧ GoodField ℚ ∧ GoodField GaussianRationalField ∧
  ∀ (K : Type) [Field K] [NumberField K], GoodField K → GlobalAt K ∧ ParameterFreeClauses K
def EndGood : Prop := EndGlobal ∧ ∃ (R : Family) (A : ArchFamily), (LeastEigenvalueAtLevel R A ∧ MaassAtLevel ∧ QuarterAtLevel R A) ∧
  ∀ (K : Type) [Field K] [NumberField K], GoodField K → LocalAt K R A ∧ AddedAt K
def EndTowers : Prop := EndGood ∧ ∀ (K : Type) [Field K] [NumberField K], LanglandsGroupStatements.Tower K → GoodField K

end GeneralLinearForms.Fields
