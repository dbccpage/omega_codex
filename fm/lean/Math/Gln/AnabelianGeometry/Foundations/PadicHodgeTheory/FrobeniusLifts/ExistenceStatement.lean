import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ExistsTiltFrobeniusLift : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∃ s : ∀ i, ConstantPreservingAut₃ B (U.L i), (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x)))
def FrobeniusLiftPushClasses : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∀ s : ∀ i, ConstantPreservingAut₃ B (U.L i), (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) → ∀ z n i, U.mu (S.V.π z) n i = Pic.push (s i) (U.mu z n i)

theorem y1s_of_parts (hFr : ExistsTiltFrobeniusLift) (hPu : FrobeniusLiftPushClasses) : Y1S := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq
  obtain ⟨s, hs⟩ := hFr l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq
  exact ⟨s, hs, hPu l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs⟩
end PadicSections.G.LocalCurveModels
