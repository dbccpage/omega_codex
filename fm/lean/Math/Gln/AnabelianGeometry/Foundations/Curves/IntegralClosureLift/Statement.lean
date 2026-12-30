import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.LiftReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def IntegralShift : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (F : Type) [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (u a : F),
  u ≠ 0 → a ∈ IntegralOverChart b u → ∃ e : ℕ, ∀ m ≥ e, u⁻¹ ^ m * a ∈ IntegralOverChart b u⁻¹
def ReductionFromIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ m : ℕ, ∀ a ∈ IntegralOverChart b M.t,
    (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 (M.t⁻¹ ^ m * a) ∈ w.2.1) →
      ∃ y ∈ IntegralOverChart b M.t⁻¹, ∀ i, M.red i y = M.red i (M.t⁻¹ ^ m * a)
def ReductionZeroSmallMultiple : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F),
  M.IsIntegralOnAllComponents x → (∀ i, M.red i x = 0) → ∃ (v : b.O) (c : F), M.IsIntegralOnAllComponents c ∧ (∀ i, M.red i (algebraMap Ω F v.1) = 0) ∧
    x = algebraMap Ω F v.1 * c ∧ (v ≠ 0 ∨ c = 0)
end PadicSections.G.LocalCurveModels
