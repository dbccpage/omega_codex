import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def TermOnPointDivisorFormula : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z), T.ComputesComposite J J' →
  ∃ δ < (1 : ℝ), ∀ (z : S.Z) (n : ℕ) (s : Fin (r + 1) × ℂ_[l] →₀ ℤ), (∀ q ∈ s.support, ‖q.2‖ < 1) → S.at z n = S.dv s →
    S'.at (J' (J z)) n + s.sum (fun q m => m • T.ep q.1 q.2) ∈ S'.C.toCe.G δ
end PadicSections.G.LocalCurveModels
