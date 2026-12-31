import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
def IntegralSubringIsClosed : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → IsClosed (D.A : Set R)
def PowerNormLossBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∀ (y : R) (n : ℕ), ‖(ϖ : ℂ_[l])‖ ^ n * ‖y‖ ^ n ≤ ‖y ^ n‖
def TeichmullerPowerNorm : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∀ (b : O) (ε : ℝ), 0 < ε → ∃ n > 0, ‖((te b : D.A) : R) ^ n‖ ≤ (‖sh b‖ + ε) ^ n
end PadicSections.G.LocalCurveModels
