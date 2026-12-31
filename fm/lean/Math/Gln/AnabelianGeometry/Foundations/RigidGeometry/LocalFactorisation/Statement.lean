import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def SingleDiscFactorisation : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ) (g : ∀ i, U.L i) (x : U.K), (∀ s, ‖yy s‖ < 1) →
    IsDiscSeriesOf U x g → (∀ i, IsPrincipalDivisorOf (g i) (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i)) → ∀ j, ∃ ψ : PowerSeries B,
      (∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n ψ‖ ≤ C) ∧ ∀ n : ℤ, U.C.co x j n =
        if n + ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), e s : ℕ) : ℤ) < 0 then 0 else
          PowerSeries.coeff (n + ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), e s : ℕ) : ℤ)).toNat
            ((∏ s ∈ Finset.univ.filter (fun s => jj s = j), (PowerSeries.X - algebraMap B (PowerSeries B) (yy s)) ^ e s) * ψ)

def DiscFactorisationAssembly : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → S) (e : ι → ℕ) (x : K), (∀ s, ‖yy s‖ < 1) →
  (∀ j, ∃ ψ : PowerSeries S, (∃ M : ℝ, ∀ n, ‖PowerSeries.coeff n ψ‖ ≤ M) ∧ ∀ n : ℤ, C.co x j n =
        if n + ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), e s : ℕ) : ℤ) < 0 then 0 else
          PowerSeries.coeff (n + ((∑ s ∈ Finset.univ.filter (fun s => jj s = j), e s : ℕ) : ℤ)).toNat
            ((∏ s ∈ Finset.univ.filter (fun s => jj s = j), (PowerSeries.X - algebraMap S (PowerSeries S) (yy s)) ^ e s) * ψ)) →
  ∃ be ∈ C.B, x = (∏ s, C.pt (jj s) (yy s) ^ e s) * be

theorem discDivisorFactorisation_of_single (hK : DiscFactorisationAssembly) (hS : SingleDiscFactorisation) : DiscDivisorFactorisation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U ι _ jj yy e g x hy hSr hdv
  exact hK r _ B U.K S.D U.C ι jj yy e x hy (hS l f r k ρ R Ω κ F B P b a ε E Y M τ S X U ι jj yy e g x hy hSr hdv)
end PadicSections.G.LocalCurveModels
