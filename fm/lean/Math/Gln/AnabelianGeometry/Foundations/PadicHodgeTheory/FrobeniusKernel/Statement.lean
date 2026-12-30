import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.FrobeniusElement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def DiscPointNotOverBad : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ j (z : B), ‖z‖ < 1 → ∀ W : HPlace κ (M.Fb (X.w j).1), ¬ M.Gd ⟨(X.w j).1, W⟩ →
    (U.Q j z).1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) ≠ W.1
def FrobeniusQuotientValueOne : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∀ s : ∀ i, ConstantPreservingAut₃ B (U.L i), (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) →
  ∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 →
    ∀ (g : U.L i) (D : HDiv B (U.L i)), IsPrincipalDivisorOf g D → D W' = 0 → Val W' ((s i).σ g / g ^ l ^ (2 * f)) 1
end PadicSections.G.LocalCurveModels
