import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscValuesOffFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (i : Fin M.n) (h : F),
  h ∈ M.V i → ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ∃ c : b.O, ArtinSchreierPicard.Val Q h c.1 ∧ ArtinSchreierPicard.Val W (M.red i h) (b.r c)
def ReductionZeroUniformlySmall : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (i : Fin M.n) (h : F),
  h ∈ M.V i → M.red i h = 0 → ∃ δ < (1 : ℝ), ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ∃ c : b.O, ArtinSchreierPicard.Val Q h c.1 ∧ ‖b.j c‖ ≤ δ
def APh : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (c : b.O) (i : Fin M.n) (u : PtL (b.r c) (M.Fb i)) (x y : F),
  IsLegendreParameter (b.r c) → M.LiftsAffineCoordinates _ i u x y → ∃ δ₀ < (1 : ℝ), ∀ δ, δ₀ ≤ δ → ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ∃ p : Pt (b.j c), IsNearValues b Q x y δ p
def APd : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (c : b.O) (i : Fin M.n) (uA uB : PtL (b.r c) (M.Fb i)) (xA yA xB yB xS yS : F),
  IsLegendreParameter (b.r c) → M.LiftsAffineCoordinates _ i uA xA yA → M.LiftsAffineCoordinates _ i uB xB yB → M.LiftsAffineCoordinates _ i (uA + uB) xS yS → ∃ δ₀ < (1 : ℝ), ∀ δ, δ₀ ≤ δ → δ < 1 → ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ →
    ∀ p q : Pt (b.j c), IsNearValues b Q xA yA δ p → IsNearValues b Q xB yB δ q → IsNearValues b Q xS yS δ (p + q)
end PadicSections.G.LocalCurveModels
