import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Ac)

def GaloisFixedSimpleZeroExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (Q : HPlace Ω F), Ac b.j k τ →
  ∃ T : F, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ T = T) ∧ ∃ π, IsUnif Q π ∧ Q.1.valuation T = Q.1.valuation π

end PadicSections.G.LocalCurveModels
