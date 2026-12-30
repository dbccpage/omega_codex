import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def TorsionClassesFiniteness : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C),
  ∀ n : ℕ, ∃ δ < (1 : ℝ), ∀ y ∈ C.toCe.G 1, l ^ n • y = 0 → y ∈ C.toCe.G δ ∧ y ∈ X.io.range
def TorsionClassesCoprimeVanishing : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C),
  ∀ p : ℕ, ¬ l ∣ p → ∀ y ∈ C.toCe.G 1, p • y = 0 → y = 0
def TorsionClassesMoving : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C),
  ∀ (T : Set Ω), T.Finite → ∀ x ∈ M.SameDiscClasses,
    x ∈ AddSubgroup.closure {x | ∃ j, ∃ z ∉ T, ∃ z' ∉ T, ‖b.j z‖ < 1 ∧ ‖b.j z'‖ < 1 ∧ x = df (X.Q j z) (X.Q j z')}

theorem torsionClasses_of_clauses (ha : TorsionClassesFiniteness) (hb : TorsionClassesCoprimeVanishing) (hc : TorsionClassesMoving) : D2 := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X
  exact ⟨ha l Ω κ F b M k r D K τ C X, hb l Ω κ F b M k r D K τ C X, hc l Ω κ F b M k r D K τ C X⟩

end PadicSections.G.LocalCurveModels
