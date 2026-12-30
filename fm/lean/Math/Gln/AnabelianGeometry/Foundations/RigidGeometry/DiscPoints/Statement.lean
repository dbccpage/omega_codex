import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltDiscPlaces : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) →
  ∃ Q : ∀ j, B → HPlace B (L (X.w j).1), ∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)

def PrincipalOfRelation : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ m : {p : Fin (r + 1) × B // ‖p.2‖ < 1} →₀ ℤ,
    Finsupp.linearCombination ℤ (fun p => C.toCe.cl (C.pt p.1.1 p.1.2)) m = 0 →
    Finsupp.linearCombination ℤ (fun p => (Pi.single (X.w p.1.1).1 (df (Q p.1.1 p.1.2) (Q p.1.1 0)) : ∀ i, Pic B (L i))) m = 0
end PadicSections.G.LocalCurveModels
