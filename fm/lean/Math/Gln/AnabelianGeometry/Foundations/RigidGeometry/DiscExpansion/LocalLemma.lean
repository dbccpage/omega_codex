import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.RegularFunctions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y0bLs
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

def IsDiscSeriesMap (B : Type) [NormedField B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (rd : ℂ_[l] → B) (Q : ∀ j, B → HPlace B (L (X.w j).1)) (j : Fin (r + 1)) (s : L (X.w j).1 → PowerSeries B) : Prop :=
    (∀ x ∈ DiscRegularFunctions X j, s (algebraMap _ _ (M.red (X.w j).1 x)) = DiscPowerSeries X rd j x) ∧
    (1 : L (X.w j).1) ∈ DiscRegularSpan X B L j ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∀ h' ∈ DiscRegularSpan X B L j, h * h' ∈ DiscRegularSpan X B L j ∧ s (h + h') = s h + s h' ∧ s (h * h') = s h * s h') ∧
    (∀ (c : B), ∀ h ∈ DiscRegularSpan X B L j, s (c • h) = c • s h) ∧ s 1 = 1 ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C) ∧
    (∀ h ∈ DiscRegularSpan X B L j, ∀ z : B, ‖z‖ < 1 → Val (Q j z) h (∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n)) ∧
    (∀ h ∈ DiscRegularSpan X B L j, s h = 0 → h = 0)
end Y0bLs

def ExistsDiscSeriesMap : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ j, ∃ s, IsDiscSeriesMap X B L rd Q j s

def DiscUniformiser : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (j : Fin (r + 1)) (z : B), ‖z‖ < 1 → IsUnif (Q j z) (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z)

def OrderOfSeriesDvd : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), ∀ (j : Fin (r + 1)) (s : L (X.w j).1 → PowerSeries B), IsDiscSeriesMap X B L rd Q j s →
  (∀ z : B, ‖z‖ < 1 → IsUnif (Q j z) (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z)) →
    ∀ h ∈ DiscRegularSpan X B L j, ∀ z : B, ‖z‖ < 1 → ∀ (n : ℕ) (g : ℕ → B), (∃ C : ℝ, ∀ m, ‖g m‖ ≤ C) →
      s h = (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ n * PowerSeries.mk g →
      (Q j z).1.valuation h ≤ (Q j z).1.valuation (algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (L (X.w j).1) z) ^ n

theorem local_series_lemma_of (hS : ExistsDiscSeriesMap) (hU : DiscUniformiser) (hO : OrderOfSeriesDvd) : LocalSeriesLemma := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q hv j
  obtain ⟨s, hA⟩ := hS l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hv j
  have hu := hU l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q hv j
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA
  exact ⟨s, a1, a2, a3, a4, a5, a6, a7, a8, hu, hO l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 Q j s ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ hu⟩
end PadicSections.G.LocalCurveModels
