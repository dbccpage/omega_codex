import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Part05
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def LogCoeffCancelsUnderNegation : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') (α w α' w' : W.K), T.ComparesIdealsNearOne W α w → (NegatedTerm T).ComparesIdealsNearOne W α' w' →
  ∀ γ, S.C.h (W.la w γ + W.la w' γ) = 0

theorem logarithm_cancellation_of_logCoeffCancels (hO1 : O1) (h1 : LogCoeffCancelsUnderNegation) : O5 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w J J' hA hI
  obtain ⟨α', w', hA'⟩ := (hO1 l f r r' k ρ R Ω κ P b a ε E S S').2 (NegatedTerm T) W
  exact ⟨NegatedTerm T, α', w', hA', negatedTerm_computes_neg T J J' hI, h1 l f r r' k ρ R Ω κ P b a ε E S S' T W α w α' w' hA hA'⟩

end PadicSections.G.LocalCurveModels
