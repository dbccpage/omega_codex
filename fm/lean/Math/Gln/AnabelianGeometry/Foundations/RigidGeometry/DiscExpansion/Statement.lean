import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.LocalLemma
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ResidueSeriesEmbedding : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ j : Fin (r + 1), ∃ (O : Subalgebra κ (M.Fb (X.w j).1)) (σ : O →ₐ[κ] PowerSeries κ),
    (O : Set (M.Fb (X.w j).1)) = M.red (X.w j).1 '' DiscRegularFunctions X j ∧ Function.Injective σ ∧
    ∀ x ∈ DiscRegularFunctions X j, ∀ y : O, (y : M.Fb (X.w j).1) = M.red (X.w j).1 x → PowerSeries.map (algebraMap κ B) (σ y) = DiscPowerSeries X rd j x

def SeriesMapBaseChange : Prop := ∀ (κ F B L : Type) [Field κ] [Field F] [Field B] [Field L] [Algebra κ F] [Algebra κ B] [Algebra B L] [Algebra F L],
  (∀ c, algebraMap F L (algebraMap κ F c) = algebraMap B L (algebraMap κ B c)) →
  (∀ s : Finset F, LinearIndependent κ (fun x : s => (x : F)) → LinearIndependent B (fun x : s => algebraMap F L x)) →
  ∀ (O : Subalgebra κ F) (σ : O →ₐ[κ] PowerSeries κ), Function.Injective σ →
  ∃ s : L → PowerSeries B,
    (∀ y : O, s (algebraMap F L y) = PowerSeries.map (algebraMap κ B) (σ y)) ∧
    (∀ h ∈ Submodule.span B (algebraMap F L '' (O : Set F)), ∀ h' ∈ Submodule.span B (algebraMap F L '' (O : Set F)),
      s (h + h') = s h + s h' ∧ s (h * h') = s h * s h') ∧
    (∀ (c : B), ∀ h ∈ Submodule.span B (algebraMap F L '' (O : Set F)), s (c • h) = c • s h) ∧
    ∀ h ∈ Submodule.span B (algebraMap F L '' (O : Set F)), s h = 0 → h = 0
end PadicSections.G.LocalCurveModels
