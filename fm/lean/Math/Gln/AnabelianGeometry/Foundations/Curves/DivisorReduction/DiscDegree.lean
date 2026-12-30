import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Defs
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section RDbS
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
def DiscDegreeHom (M : GaussModel b F) (w : M.SpecialFibrePlace) : HDiv Ω F →+ ℤ :=
  Finsupp.liftAddHom fun Q => if M.PlaceReducesTo₂ Q w then AddMonoidHom.id ℤ else 0
def DivisorsOverGoodDiscs (M : GaussModel b F) : AddSubgroup (HDiv Ω F) :=
  AddSubgroup.closure {E | ∃ (Q : HPlace Ω F) (w : M.SpecialFibrePlace), M.Gd w ∧ M.PlaceReducesTo₂ Q w ∧ E = Finsupp.single Q 1}
end RDbS
def KernelReducedFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (σ : Au l) (f c : ℕ) (D : HDiv Ω F), D ∈ GoodDifferenceDivisors M →
    (∀ i, DivisorReductionHom M D i ∈ Prin κ (M.Fb i)) → M.IsRationalAction k τ → IsIsometryFixingField k σ → (∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ l ^ f‖ < 1) →
    HDiv.push (τ σ) D ∈ DivisorsOverGoodDiscs M ∧ ∀ i, ∃ h : M.Fb i, h ≠ 0 ∧
      IsDivOf κ (M.Fb i) h (DivisorReductionHom M (l ^ c • (HDiv.push (τ σ) D - l ^ f • D)) i) ∧
      ∀ W : HPlace κ (M.Fb i), ¬ M.Gd ⟨i, W⟩ → ∀ π, IsUnif W π → W.1.valuation (h - 1) ≤ W.1.valuation π ^ (l ^ c)
def KernelFunctionLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  ∃ n : ℕ, ∀ h : ∀ i, M.Fb i, (∀ i, h i ≠ 0) →
    (∀ i (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → ∀ π, IsUnif W π → W.1.valuation (h i - 1) ≤ W.1.valuation π ^ n) →
    ∃ (y : F) (E : HDiv Ω F), IsPrincipalDivisorOf y E ∧ E ∈ DivisorsOverGoodDiscs M ∧
      ∀ w : M.SpecialFibrePlace, M.Gd w → ∀ E' : ∀ i, HDiv κ (M.Fb i), (∀ i, IsDivOf κ (M.Fb i) (h i) (E' i)) → DiscDegreeHom M w E = E' w.1 w.2
def KernelGoodDiscDegree : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  GoodDifferenceDivisors M ≤ DivisorsOverGoodDiscs M ∧ (∀ E ∈ DivisorsOverGoodDiscs M, ∀ w : M.SpecialFibrePlace, M.Gd w → DiscDegreeHom M w E = DivisorReductionHom M E w.1 w.2) ∧
    ∀ E ∈ DivisorsOverGoodDiscs M, (∀ w : M.SpecialFibrePlace, M.Gd w → DiscDegreeHom M w E = 0) → (QuotientAddGroup.mk E : Pic Ω F) ∈ M.SameDiscClasses
end PadicSections.G.LocalCurveModels
