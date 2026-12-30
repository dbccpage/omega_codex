import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {K : Type} [Field K] (C : CoordinateChart K) (S : ValuationSubringSet K)
def IsEigenvalueFamily (r b : ℕ) (A : ℕ → ClosureCoordinateTuple C → Multiset HR.Qb) : Prop := (∃ E : IntermediateField ℚ HR.Qb, FiniteDimensional ℚ E ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, ∀ i, (A n z).esymm i ∈ E) ∧
  ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, (A n z).card = r ∧ A n (th C 1 z) = A n z ∧ (∀ i, 1 ≤ i → A (n * i) z = (A n z).map (· ^ i)) ∧
    ∀ a ∈ A n z, a ≠ 0 ∧ IsIntegral ℤ ((C.p : HR.Qb) ^ (b * n) * a) ∧ IsIntegral ℤ ((C.p : HR.Qb) ^ (b * n) * a⁻¹)
def IsUnitCoeffTorsionSeparated (De : HR.UnitsGroupRing₂) : Prop := De ≠ 0 ∧ ∀ x ∈ De.coeff.support, IsUnit (De.coeff x) ∧ ∀ y ∈ De.coeff.support, IsOfFinOrder (x / y) → x = y
def Cof [Fact C.p.Prime] (e : ℕ) (A : ℕ → ClosureCoordinateTuple C → Multiset HR.Qb) : Prop := ∃ (S' : ValuationSubringSet K) (De : HR.UnitsGroupRing₂) (h : ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb) (n₀ : ℕ), S ⊆ S' ∧ S'.Finite ∧ IsUnitCoeffTorsionSeparated De ∧ IsFiniteSumOfTermsOnPoints C S' e 1 h ∧
  ∀ n, n₀ ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n, h n (fun _ => z) = (De.coeff.sum fun x c => (c : HR.Qb) * (x : HR.Qb) ^ (n / e)) * (A n z).sum
def Quo [Fact C.p.Prime] (j : HR.Qb →+* PadicAlgCl C.p) (e : ℕ) (A : ℕ → ClosureCoordinateTuple C → Multiset HR.Qb) : Prop := ∃ (S' : ValuationSubringSet K) (N N' : ℕ) (U : Fin N → Sys C C.p S') (U' : Fin N' → Sys C C.p S')
  (ga : Fin N → (PadicAlgCl C.p)ˣ) (ga' : Fin N' → (PadicAlgCl C.p)ˣ), S ⊆ S' ∧ S'.Finite ∧ (∀ i, (U i).c = e) ∧ (∀ i, (U' i).c = e) ∧ ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n,
    (A n z).map j + ∑ i, ((U' i).ev n z).map ((ga' i : PadicAlgCl C.p) ^ (n / e) * ·) = ∑ i, ((U i).ev n z).map ((ga i : PadicAlgCl C.p) ^ (n / e) * ·)
def Out (PP : ValuationSubring HR.Qb) (A : ℕ → ClosureCoordinateTuple C → Multiset HR.Qb) : Prop := ∃ (S' : ValuationSubringSet K) (m Ne : ℕ), S ⊆ S' ∧ S'.Finite ∧ 1 ≤ Ne ∧ ∀ c : ℕ, 1 ≤ c →
  ∃ (m' : ℕ) (U₁ : GK K →* GL (Fin (m + m')) (PP ⧸ Ideal.span {((C.p : PP) ^ c)})) (U₂ : GK K →* GL (Fin m') (PP ⧸ Ideal.span {((C.p : PP) ^ c)})),
    IsOpen (U₁.ker : Set (GK K)) ∧ IsOpen (U₂.ker : Set (GK K)) ∧ (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S' → ∀ g, InertAt g s → U₁ g = 1 ∧ U₂ g = 1) ∧
    ∀ n, ∀ z ∈ RationalChartPoints C S' n, ∀ s g, ValuationLiesOverPoint C s z → Fr C.p g s (C.f * n) → (U₁ g⁻¹).val.charpoly =
        (((A n z).filter fun a => PP.valuation a = 1).map fun a => Polynomial.X - Polynomial.C (reduceModPrimePow₃ PP C.p c a)).prod * (U₂ g⁻¹).val.charpoly ∧
      ∀ a ∈ A n z, PP.valuation a ≠ 1 → PP.valuation (a ^ Ne) ≤ PP.valuation ((C.p : HR.Qb) ^ n) ∨ PP.valuation ((a ^ Ne)⁻¹) ≤ PP.valuation ((C.p : HR.Qb) ^ n)
def HCof : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (W : Sys C l S),
  IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → W.c = 1 → W.Simple → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  ∃ (b e₀ : ℕ) (A : ℕ → ClosureCoordinateTuple C → Multiset HR.Qb), IsEigenvalueFamily C S W.d b A ∧ (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, W.ev n z = (A n z).map j) ∧ ∀ e, e.Prime → e₀ ≤ e → Cof C S e A
def QuotientForAll : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl C.p) r b e A,
  IsAdmissibleCurveCoordinates C ka S → 1 ≤ e → IsEigenvalueFamily C S r b A → Cof C S e A → Quo C S j e A
def DescentForAll : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (PP : ValuationSubring HR.Qb) r b e₀ A (t : HR.Qbˣ),
  IsAdmissibleCurveCoordinates C ka S → PP.valuation (C.p : HR.Qb) < 1 → IsEigenvalueFamily C S r b A → (∀ j e, e.Prime → e₀ ≤ e → Quo C S j e A) → Out C S PP fun n z => (A n z).map ((t : HR.Qb) ^ n * ·)
def LCof : Prop := IsotypicSumOnSquare → TestCharactersExist → HCof
def LKey : Prop := LocalSystemEquidistribution.Cen → SymmetricFunctionAlgebra.Div → Key
def QuotientImplication : Prop := WeakChebotarevFunctionField → HDw → Key → QuotientForAll
def BrauerDescentImplication : Prop := WeakChebotarevFunctionField → GreenBrauerCharacters.BrauerInductionNilpotent → DescentForAll
def UnramifiedReductionImplication : Prop := HCh → HCof → QuotientForAll → DescentForAll → URv
def LDw : Prop := DworkTheory.ArtinHasseSplitting → DworkTheory.Tr → SymmetricFunctionAlgebra.Slope → DworkTheory.Split → DworkTheory.Lang → HDw
end PadicSections.G.FunctionFieldLanglands
