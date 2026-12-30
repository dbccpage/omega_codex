import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Statement
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem residue_field_alg_closure_of (h : M0) : ResidueFieldIsAlgClosure := by
  intro l _ Ω κ _ _ b
  obtain ⟨h1, h2, -⟩ := (h l Ω Ω).2 κ b
  exact ⟨h1, b.ok.1.2.1, h2⟩
end PadicSections.G.LocalCurveModels
