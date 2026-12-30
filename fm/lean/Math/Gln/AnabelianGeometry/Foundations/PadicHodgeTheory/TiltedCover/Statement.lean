import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ResidueFieldIsAlgClosure : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ], ConstantFieldWithResidueMap l Ω κ → CharP κ l ∧ IsAlgClosed κ ∧ PadicSections.V.IsAlgebraicOverFiniteField κ
def TiltCoverComparison : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∃ (rd : ℂ_[l] → B) (K : Type) (_ : NormedCommRing K) (C : PolarGapLaurentChart S.D B K) (ψ : S.Z →+ C.toCe.Z l),
    (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) ∧ (∀ c, C.ι c = rd c.1) ∧ S.C.LiftsCoefficientMap C Y.fl ρ ψ ∧ Function.Bijective ψ
def DiscPointsClassMap : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∃ (Q : ∀ j, B → HPlace B (L (X.w j).1)) (m : C.toCe.G 1 →+ ∀ i, Pic B (L i)),
  ∀ j z, ‖z‖ < 1 → (∀ h, m ⟨C.toCe.cl (C.pt j z), h⟩ = Pi.single (X.w j).1 (df (Q j z) (Q j 0))) ∧ ∀ x ∈ M.V (X.w j).1,
    (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) → Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)
theorem y0_of_parts (h0 : X0) (hK : ResidueFieldIsAlgClosure) (hC : TiltCoverComparison) (hP : DiscPointsClassMap) : Y0 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X
  obtain ⟨hch, hac, hfb⟩ := hK l Ω κ b
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  have hL : ∀ i, ∃ (L : Type) (_ : Field L) (_ : Algebra B L) (_ : Algebra (M.Fb i) L), IsConstantFieldExtension₄ l κ (M.Fb i) B L :=
    fun i => h0 l κ (M.Fb i) B (Fact.out) hch hac hfb hB (M.rd i).1
  choose L hF hA1 hA2 hX using hL
  obtain ⟨rd, K, hK', C, ψ, h1, h2, h3, h4⟩ := hC l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  obtain ⟨Q, m, hpt⟩ := hP l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2
  exact ⟨⟨L, hF, hA1, hA2, K, hK', C, ψ, Q, m, rd, ⟨hX, h1, h2, h3, h4⟩, hpt⟩⟩
end PadicSections.G.LocalCurveModels
