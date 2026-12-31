import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def AbelFactorisation : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ c : ℕ, ∀ (N : ℕ) (jj : Fin N → Fin (r + 1)) (yy : Fin N → B) (nn : Fin N → ℤ) (h : ∀ i, U.L i),
    (∀ s, ‖yy s‖ < 1) →
    (∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → Val W' (h i) 1) →
    (∀ i, IsPrincipalDivisorOf (h i) ((∑ s, nn s • Pi.single (X.w (jj s)).1 (Finsupp.single (U.Q (jj s) (yy s)) 1 - Finsupp.single (U.Q (jj s) 0) 1) : ∀ i, HDiv B (U.L i)) i)) →
    ∃ x ∈ U.C.A, ∃ y ∈ U.C.B, ∃ t : B, ‖t‖ = 1 ∧ ‖x - U.C.c t‖ < 1 ∧
      ∏ s, U.C.pt (jj s) (yy s) ^ (l ^ c * (nn s).toNat) = x * y * ∏ s, U.C.pt (jj s) (yy s) ^ (l ^ c * (-nn s).toNat)
end PadicSections.G.LocalCurveModels
