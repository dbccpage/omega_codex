import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Statement

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

variable {K : Type} [Field K] [NumberField K]
section
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet
variable [AdeleTopologyProperties K]
def IsEps (v : Pl K) (f : Form K) (β : Multiset ℂ) (a : ℤ) (w : ℂ) : Prop := (∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧ ‖w‖ = 1 ∧
  ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] D, IsDif D → ∃ r > (0 : ℝ), ∀ φ, InCuspidalClass f φ → ∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g,
    w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ s g = r * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g
def epsilonExponentAndRootNumber (v : Pl K) (f : Form K) : ℤ × ℂ := Classical.epsilon fun x => IsEps v f (lr (FunctorialLifts₂.sat f) v) x.1 x.2
def cond (Y : RealIsobaricSum K) (v : Pl K) : ℤ := ∑ i, (epsilonExponentAndRootNumber v (Y.f i)).1
def root (Y : RealIsobaricSum K) (v : Pl K) : ℂ := ∏ i, (epsilonExponentAndRootNumber v (Y.f i)).2
variable (K)
def Local : Prop := ∀ (f : Form K) v, Eigen f → ∀ β a w, IsEps v f β a w ↔ β = lr (FunctorialLifts₂.sat f) v ∧ (a, w) = epsilonExponentAndRootNumber v f
def Iwahori : Prop := ∀ (f : Form K) v (α : List ℂ) D (d : ℕ), HasIwahoriExponents v f α → IsDif D → ‖pv v D.val‖ = q v ^ d → (epsilonExponentAndRootNumber v f).1 = f.n - (lr (FunctorialLifts₂.sat f) v).card ∧
  ∃ r > (0 : ℝ), (epsilonExponentAndRootNumber v f).2 = r * α.prod ^ d * (α.map (-·)).prod / ((lr (FunctorialLifts₂.sat f) v).map (-·)).prod
def Product : Prop := ∀ (Y : RealIsobaricSum K) γ, Has Y γ → (∀ᶠ v in cofinite, cond Y v = 0 ∧ root Y v = 1) ∧ (∃ μ N ε, HasFunctionalEquation q (lr γ) μ N ε) ∧ ∀ μ N ε, HasFunctionalEquation q (lr γ) μ N ε → ∃ k : ℤ, μ.sum.re = k ∧
  N = |(discr K : ℝ)| ^ Y.rank * ∏ᶠ v, q v ^ cond Y v ∧ ε = I ^ (k - Y.rank * InfinitePlace.nrComplexPlaces K) * ∏ᶠ v, root Y v
def Equal (R : Family) : Prop := ∀ (Y : RealIsobaricSum K) γ, Has Y γ → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v →
  0 ≤ cond Y v ∧ cond Y v = artin (inert t) (R t γ) (lr γ v)
end

def JoinEps : Prop := FormsOfAllRanks.Statement.RiemannHypothesis → FormsOfAllRanks.Statement.RankOne → Main.Everywhere ℚ →
  ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], Main.Unramified K → WeakInduction ℚ K → Local K ∧ Iwahori K ∧ Product K
def JoinEqual : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers →
  ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], Local K ∧ Iwahori K ∧ Product K ∧ Equal K R

end GeneralLinearForms.EpsilonFactors₂
