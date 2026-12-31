import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.LocalLemma
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def SpanParameterDivision : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (j : Fin (r + 1)) (s : L (X.w j).1 → PowerSeries B), IsDiscSeriesMap X B L rd Q j s → ∀ z : B, ‖z‖ < 1 →
  ∀ h ∈ DiscRegularSpan X B L j, ∃ S' ∈ DiscRegularSpan X B L j, ∃ a' ∈ DiscRegularSpan X B L j,
    (∑' n : ℕ, PowerSeries.coeff n (s S') * z ^ n) ≠ 0 ∧
    S' * (h - algebraMap B (L (X.w j).1) (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n)) =
      (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) * a'
end PadicSections.G.LocalCurveModels
