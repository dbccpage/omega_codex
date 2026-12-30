import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def A0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), IsFunField Ω F → ∃ (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F), ArtinSchreierPicard.Ac b.j k τ
end PadicSections.G.LocalCurveModels
