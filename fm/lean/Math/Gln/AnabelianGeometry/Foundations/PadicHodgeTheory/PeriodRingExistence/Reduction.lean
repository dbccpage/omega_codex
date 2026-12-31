import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.PadicComplexField

namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem bmaxPeriodRingExistence_of_core (hTx : PadicSections.G.SectionDatumSenTheory.ExistsTilt₂) (hM1 : M1) (hC : PadicSections.G.PeriodRingExistenceStatement.Core) : BmaxPeriodRingExistence := by
  intro l _ k ϖ q hU
  obtain ⟨B, _, _, O, sh, θ₀, hT⟩ := hTx l ℂ_[l] (PadicSections.G.PadicComplexField.big l)
  obtain ⟨R0, _, al, A, pr, te, θ, hS⟩ := hM1 l B O sh θ₀ k ϖ q hT hU
  obtain ⟨R, _, D, te', θ', h⟩ := hC l B O sh θ₀ k ϖ q R0 al A pr te θ hT hU hS
  exact ⟨B, _, O, sh, R, _, D, te', θ', h⟩

end PadicSections.G.HilbertFormsHodgeTate
