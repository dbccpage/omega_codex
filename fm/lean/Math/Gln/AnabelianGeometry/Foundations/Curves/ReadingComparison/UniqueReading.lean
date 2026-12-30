import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsC
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}
  (X : ModelInDiscsAtInfinity M τ S.C)
theorem existsUnique_reading_uc (h3 : G3) (hy : Y0) (hU : U0) (i : Fin M.n) (u : PtL a (M.Fb i)) : ∃! J, IsInducedByPoint X E i u J := by
  obtain ⟨_, hG⟩ := h3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, aB, ⟨Y⟩⟩ := (hG k ρ f R P).2 E
  obtain ⟨U⟩ := hy l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  exact (hU l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u).2.1
end PXsC
end PadicSections.G.LocalCurveModels
