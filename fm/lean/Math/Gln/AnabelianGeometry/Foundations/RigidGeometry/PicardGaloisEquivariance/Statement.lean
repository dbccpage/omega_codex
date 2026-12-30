import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def CoverPointGaloisEquivariant : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), M.ActsWithinComponentClasses k τ →
  ∀ σ y z, IsIsometryFixingField k σ → X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (S.V.g σ z)
def SystemUniqueCoverPoint : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), M.ActsWithinComponentClasses k τ →
  ∀ y ∈ CompatibleDivisionSequences l _, (∀ n, y n ∈ M.SameDiscClasses) → ∃! z, X.PicardSequenceMapsTo y z
def EquivariantMapVanishing : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), M.ActsWithinComponentClasses k τ →
  ∀ j : CoverHom E S, S.C.toCe.IsRadiusContinuous E.C.toCe j.toAddMonoidHom → (∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) → (∀ z, S.at z 0 = 0 → j z = 0) → j = 0
theorem picardGaloisEquivariance_of_clauses (ha : CoverPointGaloisEquivariant) (hb : SystemUniqueCoverPoint) (hc : EquivariantMapVanishing) : K1 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X hS
  exact ⟨ha l f r k ρ R Ω κ F B P b a ε E Y M τ S X hS, hb l f r k ρ R Ω κ F B P b a ε E Y M τ S X hS,
    hc l f r k ρ R Ω κ F B P b a ε E Y M τ S X hS⟩
end PadicSections.G.LocalCurveModels
