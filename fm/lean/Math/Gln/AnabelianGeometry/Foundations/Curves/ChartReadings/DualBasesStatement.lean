import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def PartsHaveDualBases : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) ε (M : GaussModel b F) (i : Fin M.n),
  IsSupersingularParameter l ε a → ∃ (n : ℕ) (u u' : Fin n → PtL a (M.Fb i)) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N
def StableUnderQuaternions : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (_U : TiltedModelCover X Y) (q : Fin 2),
  ∀ j ∈ InducedHomLattice X E, Y.I q ∘ₗ j ∈ InducedHomLattice X E
def ReadingQuaternionReduction : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (_U : TiltedModelCover X Y) i (n : ℕ) (u u' : Fin n → PtL a (M.Fb i)) (N : ℕ),
  IsDualBasisOfMaps a Set.univ Set.univ u u' N → ∀ v J, IsInducedByPoint X E i v J → ∃ (N' : ℤ) (c : Fin n → Fin 4 → ℤ) (Js : Fin n → CoverHom E S), N' ≠ 0 ∧ (∀ s, IsInducedByPoint X E i (u' s) (Js s)) ∧
    N' • J = ∑ s, (c s 0 • Js s + c s 1 • (Y.I 0 ∘ₗ Js s) + c s 2 • (Y.I 1 ∘ₗ Js s) + c s 3 • ((Y.I 0 * Y.I 1) ∘ₗ Js s))
end PadicSections.G.LocalCurveModels
