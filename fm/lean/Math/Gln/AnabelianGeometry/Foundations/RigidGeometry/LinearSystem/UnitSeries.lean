import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def NonvanishingSeriesIsUnit : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (S : Sv P r) (x : S.K),
  x ∈ RationalSeriesSubring₂ S → (∀ j, ∃ n, S.C.co x j n ≠ 0) → ∃ y ∈ RationalSeriesSubring₂ S, x * y = 1
end PadicSections.G.LocalCurveModels.Q
