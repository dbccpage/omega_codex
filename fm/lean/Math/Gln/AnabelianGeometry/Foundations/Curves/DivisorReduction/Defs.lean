import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section RDS
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
def PlaceReduction (M : GaussModel b F) (Q : HPlace Ω F) : ∀ i, HDiv κ (M.Fb i) :=
  if h : ∃ w : M.SpecialFibrePlace, M.Gd w ∧ M.PlaceReducesTo₂ Q w then Pi.single h.choose.1 (Finsupp.single h.choose.2 1) else 0
def DivisorReductionHom (M : GaussModel b F) : HDiv Ω F →+ ∀ i, HDiv κ (M.Fb i) :=
  Finsupp.liftAddHom fun Q => zmultiplesHom _ (PlaceReduction M Q)
def GoodDifferenceDivisors (M : GaussModel b F) : AddSubgroup (HDiv Ω F) :=
  AddSubgroup.closure {D | ∃ (Q Q' : HPlace Ω F) (w w' : M.SpecialFibrePlace), M.Gd w ∧ M.Gd w' ∧ M.PlaceReducesTo₂ Q w ∧ M.PlaceReducesTo₂ Q' w' ∧ w.1 = w'.1 ∧
    D = Finsupp.single Q 1 - Finsupp.single Q' 1}
end RDS
def PrincipalReducesToPrincipal : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (D : HDiv Ω F), D ∈ GoodDifferenceDivisors M → D ∈ Prin Ω F → ∀ i, DivisorReductionHom M D i ∈ Prin κ (M.Fb i)
def DivisorReductionKernel : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  ∃ c : ℕ, ∀ (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (σ : Au l) (f : ℕ) (D : HDiv Ω F), D ∈ GoodDifferenceDivisors M →
    (∀ i, DivisorReductionHom M D i ∈ Prin κ (M.Fb i)) → M.IsRationalAction k τ → IsIsometryFixingField k σ → (∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ l ^ f‖ < 1) →
    l ^ c • (Pic.push (τ σ) (QuotientAddGroup.mk D : Pic Ω F) - l ^ f • (QuotientAddGroup.mk D : Pic Ω F)) ∈ M.SameDiscClasses
end PadicSections.G.LocalCurveModels
