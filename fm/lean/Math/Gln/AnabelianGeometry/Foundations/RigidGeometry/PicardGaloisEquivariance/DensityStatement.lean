import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscPointClassesDense : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F]
    [Algebra Ω F] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (z : S.Z) (n : ℕ) (δ : ℝ), 0 < δ →
  ∃ x, ∃ h : x ∈ M.SameDiscClasses, S.at z n - X.io ⟨x, h⟩ ∈ S.C.toCe.G δ
def PicClassFixedByOpenSubgroup : Prop := ∀ (l r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) τ (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), ∀ x ∈ M.SameDiscClasses,
  ∃ k'' : FinitePadicSubfield l, ∀ h, IsIsometryFixingField k'' h → IsIsometryFixingField k h ∧ Pic.push (τ h) x = x
def PrimePowerMultiplesShrink : Prop := ∀ (l : ℕ) (K : Type) [NormedCommRing K] (C : Ce K) (ρ δ : ℝ), l.Prime → ‖(l : K)‖ < 1 → ρ < 1 → 0 < δ →
  ∃ m : ℕ, ∀ g ∈ C.G ρ, l ^ m • g ∈ C.G δ
def PicClassIsSystemLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  IsAlgClosed Ω → IsFunField Ω F → ∀ x ∈ M.SameDiscClasses, ∀ N : ℕ, ∃ y ∈ CompatibleDivisionSequences l (Pic Ω F), y N = x
end PadicSections.G.LocalCurveModels
