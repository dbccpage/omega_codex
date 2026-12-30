import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FinitePartPositiveDivisor : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ c : ℕ, ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ) (jj' : ι' → Fin (r + 1)) (yy' : ι' → B) (m' : ι' → ℕ)
    (h f0 : ∀ i, U.L i) (x0 : U.K), (∀ s, ‖yy s‖ < 1) → (∀ s, ‖yy' s‖ < 1) →
    (∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → Val W' (h i) 1) →
    x0 ∈ U.C.A → IsDiscSeriesOf U x0 f0 → (∀ i, IsPrincipalDivisorOf (f0 i) (DiscPointDivisor₃ U jj' yy' (fun s => (m' s : ℤ)) i)) →
    (∀ i, IsPrincipalDivisorOf (h i ^ l ^ c * f0 i ^ l ^ c) (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i)) →
    ∃ x1 ∈ U.C.A, IsDiscSeriesOf U x1 (fun i => h i ^ l ^ c * f0 i ^ l ^ c)
end PadicSections.G.LocalCurveModels
