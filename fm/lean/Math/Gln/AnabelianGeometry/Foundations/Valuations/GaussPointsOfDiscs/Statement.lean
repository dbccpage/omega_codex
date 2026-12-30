import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def PlaceLiesOverDiscGaussPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (f u : F) (V : ValuationSubring F), IsFunField Ω F → Transcendental Ω f → LiesOverGaussPoint₂ b u V →
  ∃ c r : Ω, r ≠ 0 ∧ LiesOverGaussPoint₂ b ((f - algebraMap Ω F c) / algebraMap Ω F r) V

def ExistsFunctionAddingDisc : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (f : F) (c r : Ω) (V : ValuationSubring F), IsFunField Ω F → Transcendental Ω f →
  r ≠ 0 → LiesOverGaussPoint₂ b ((f - algebraMap Ω F c) / algebraMap Ω F r) V →
  ∃ g ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})),
    (∀ W, LiesOverGaussPoint₂ b f W → LiesOverGaussPoint₂ b g W) ∧ LiesOverGaussPoint₂ b g V

end PadicSections.G.LocalCurveModels
