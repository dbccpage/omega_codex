import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.FreenessStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3T
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
def IsWittLiftOfTeichmuller (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (om : WittVector l O →+* R) : Prop :=
  (∀ x, om x ∈ D.A) ∧ (∀ b, om (WittVector.teichmuller l b) = te b) ∧
  ∀ (x : WittVector l O) (d : ℕ → O), (∀ i, d i ^ (l ^ i) = x.coeff i) →
    HasSum (fun i => (l : R) ^ i * ((te (d i) : D.A) : R)) (om x)
end P3T
def WittLiftExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]), D.IsTeichmullerThetaPair te θ → ∃ om : WittVector l O →+* R, IsWittLiftOfTeichmuller D te om
def WittLiftTranslatesOrthogonal : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]), D.IsTeichmullerThetaPair te θ → ∀ e : ℕ, ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ → ∀ om, IsWittLiftOfTeichmuller D te om →
  ∀ (x : Fin e → WittVector l O) (i : Fin e), ‖D.al ϖ ^ (i : ℕ) * om (x i)‖ ≤ ‖∑ j : Fin e, D.al ϖ ^ (j : ℕ) * om (x j)‖
def WittLiftInjectiveFrobeniusBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]), D.IsTeichmullerThetaPair te θ → ∀ om, IsWittLiftOfTeichmuller D te om → (∀ x, om x = 0 → x = 0) ∧
  ∀ x y : WittVector l O, (∀ i, y.coeff i = x.coeff i ^ l) → ‖om y‖ ≤ ‖om x‖
end PadicSections.G.LocalCurveModels
