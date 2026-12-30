import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def VanishingOrderDivisibility : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (j : Fin (r + 1)) (q : ℕ) (cs : Fin q → B) (xs : Fin q → F) (Z : Finset B) (kk : B → ℕ), (∀ e, xs e ∈ DiscRegularFunctions X j) →
    (∀ z ∈ Z, ‖z‖ < 1 ∧ (U.Q j z).1.valuation (∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e))) ≤
      (U.Q j z).1.valuation (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) - algebraMap B (U.L (X.w j).1) z) ^ kk z) →
    ∃ ψ : PowerSeries B, (∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n ψ‖ ≤ C) ∧
      ∑ e, cs e • DiscPowerSeries X U.rd j (xs e) = (∏ z ∈ Z, (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ kk z) * ψ

def DiscPointsDistinctPlaces : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (j j' : Fin (r + 1)) (z z' : B), ‖z‖ < 1 → ‖z'‖ < 1 →
    (Pi.single (X.w j').1 (Finsupp.single (U.Q j' z') (1 : ℤ)) : ∀ i, HDiv B (U.L i)) (X.w j).1 (U.Q j z) = if j' = j ∧ z' = z then 1 else 0
end PadicSections.G.LocalCurveModels
