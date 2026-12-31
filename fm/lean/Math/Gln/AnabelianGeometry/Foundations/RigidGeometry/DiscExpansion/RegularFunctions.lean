import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y0bL
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

def DiscRegularFunctions (j : Fin (r + 1)) : Set F := {x | x ∈ M.V (X.w j).1 ∧ ∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1}

def DiscRegularSpan (B : Type) [Field B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (j : Fin (r + 1)) : Submodule B (L (X.w j).1) :=
  Submodule.span B ((fun x => algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 x)) '' DiscRegularFunctions X j)

def DiscPowerSeries {B : Type} [Field B] (rd : ℂ_[l] → B) (j : Fin (r + 1)) (x : F) : PowerSeries B :=
  PowerSeries.mk fun n => rd (S.C.co (X.ex x) j n)

def LocalSeriesClauses (B : Type) [NormedField B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (rd : ℂ_[l] → B) (Q : ∀ j, B → HPlace B (L (X.w j).1)) (j : Fin (r + 1)) : Prop :=
  ∃ s : L (X.w j).1 → PowerSeries B,
    (∀ x ∈ DiscRegularFunctions X j, s (algebraMap _ _ (M.red (X.w j).1 x)) = DiscPowerSeries X rd j x) ∧
    (1 : L (X.w j).1) ∈ DiscRegularSpan X B L j ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∀ h' ∈ DiscRegularSpan X B L j, h * h' ∈ DiscRegularSpan X B L j ∧ s (h + h') = s h + s h' ∧ s (h * h') = s h * s h') ∧
    (∀ (c : B), ∀ h ∈ DiscRegularSpan X B L j, s (c • h) = c • s h) ∧ s 1 = 1 ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C) ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∀ z : B, ‖z‖ < 1 → Val (Q j z) h (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n)) ∧
    (∀ h ∈ DiscRegularSpan X B L j, s h = 0 → h = 0) ∧
    (∀ z : B, ‖z‖ < 1 → IsUnif (Q j z) (algebraMap _ _ (M.red (X.w j).1 (X.ta j)) - algebraMap B _ z)) ∧
    ∀ h ∈ DiscRegularSpan X B L j, ∀ z : B, ‖z‖ < 1 → ∀ (n : ℕ) (g : ℕ → B), (∃ C : ℝ, ∀ m, ‖g m‖ ≤ C) →
      s h = (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ n * PowerSeries.mk g →
      (Q j z).1.valuation h ≤ (Q j z).1.valuation (algebraMap _ _ (M.red (X.w j).1 (X.ta j)) - algebraMap B _ z) ^ n
end Y0bL

def LocalSeriesLemma : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ j, LocalSeriesClauses X B L rd Q j

def LocalSeriesLemmaMu : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) j,
  LocalSeriesClauses X B U.L U.rd U.Q j

theorem local_series_lemma_mu_of (h : LocalSeriesLemma) : LocalSeriesLemmaMu := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j
  exact h l f r k ρ R Ω κ F B P b a ε E Y M τ S X U.L U.xt.1 U.rd U.xt.2.1 U.Q (fun j z hz => (U.pt j z hz).2) j
end PadicSections.G.LocalCurveModels
