import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ActionOnDiscPoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def PushedPlaceValues : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∀ s : ∀ i, ConstantPreservingAut₃ B (U.L i), (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) →
  ∀ j (z : B), ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
    Val (HPlace.push (s (X.w j).1) (U.Q j z)) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * (z ^ l ^ (2 * f)) ^ n)
def PlaceEqOfDiscValues : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ j (z : B), ‖z‖ < 1 → ∀ Q' : HPlace B (U.L (X.w j).1), (∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
    Val Q' (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * z ^ n)) → Q' = U.Q j z

theorem frobeniusLiftPushPlace_of_pushedPlaceValues (h1 : PushedPlaceValues) (h2 : PlaceEqOfDiscValues) : FrobeniusLiftPushPlace := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq s hs j z hz
  have hq : l ^ (2 * f) ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hzq : ‖z ^ l ^ (2 * f)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hq
  exact h2 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j _ hzq _
    (h1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs j z hz)
end PadicSections.G.LocalCurveModels
