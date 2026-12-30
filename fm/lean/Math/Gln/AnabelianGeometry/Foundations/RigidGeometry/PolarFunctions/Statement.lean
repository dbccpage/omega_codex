import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FinitePolarPart : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ C.A, ∀ y0 ∈ C.B, U1 x0 → U1 y0 → ∏ s, C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∃ f0 : ∀ i, L i, IsSeriesOfFunction X L rd C x0 f0 ∧ ∀ i, f0 i ≠ 0

def SeriesOrderBound : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ C.A, ∀ y0 ∈ C.B, U1 x0 → U1 y0 → ∏ s, C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∀ f0 : ∀ i, L i, IsSeriesOfFunction X L rd C x0 f0 → ∀ i (W : HPlace B (L i)) (t : L i), IsUnif W t →
    W.1.valuation (f0 i) ≤ W.1.valuation t ^ (DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i W)

def DivisorEqOfDegreeZero : Prop := ∀ (B L : Type) [Field B] [IsAlgClosed B] [Field L] [Algebra B L], IsFunField B L →
  ∀ (f : L) (D : HDiv B L), f ≠ 0 → HDiv.deg D = 0 →
    (∀ (W : HPlace B L) (t : L), IsUnif W t → W.1.valuation f ≤ W.1.valuation t ^ D W) → IsPrincipalDivisorOf f D
end PadicSections.G.LocalCurveModels
