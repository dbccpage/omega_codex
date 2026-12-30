import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def CoefficientsFromResidueField : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → ∀ j : Fin (r + 1),
  ∀ x ∈ DiscRegularFunctions X j, ∀ n : ℕ, ∃ c : κ, rd (S.C.co (X.ex x) j n) = algebraMap κ B c

def ReductionEqIffSeriesEq : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → ∀ j : Fin (r + 1),
  ∀ x ∈ DiscRegularFunctions X j, ∀ x' ∈ DiscRegularFunctions X j, (M.red (X.w j).1 x = M.red (X.w j).1 x' ↔ DiscPowerSeries X rd j x = DiscPowerSeries X rd j x')

def RegularSeriesRingHom : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → ∀ j : Fin (r + 1),
  (1 : F) ∈ DiscRegularFunctions X j ∧ DiscPowerSeries X rd j 1 = 1 ∧
  (∀ x ∈ DiscRegularFunctions X j, ∀ x' ∈ DiscRegularFunctions X j, x + x' ∈ DiscRegularFunctions X j ∧ x * x' ∈ DiscRegularFunctions X j ∧
    DiscPowerSeries X rd j (x + x') = DiscPowerSeries X rd j x + DiscPowerSeries X rd j x' ∧ DiscPowerSeries X rd j (x * x') = DiscPowerSeries X rd j x * DiscPowerSeries X rd j x') ∧
  ∀ (c : κ), ∀ x ∈ DiscRegularFunctions X j, ∃ x'' ∈ DiscRegularFunctions X j, M.red (X.w j).1 x'' = c • M.red (X.w j).1 x ∧
    DiscPowerSeries X rd j x'' = algebraMap κ B c • DiscPowerSeries X rd j x
end PadicSections.G.LocalCurveModels
