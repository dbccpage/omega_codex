import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.FactorisationStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.RegularFunctions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y1eD
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

def DiscPointDivisor₃ (U : TiltedModelCover X Y) {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ) : ∀ i, HDiv B (U.L i) :=
  ∑ s, e s • Pi.single (X.w (jj s)).1 (Finsupp.single (U.Q (jj s) (yy s)) 1 - Finsupp.single (U.Q (jj s) 0) 1)

def IsDiscSeriesOf (U : TiltedModelCover X Y) (x : U.K) (g : ∀ i, U.L i) : Prop :=
  ∀ j, ∃ (N q : ℕ) (cs : Fin q → B) (xs : Fin q → F), (∀ e, xs e ∈ DiscRegularFunctions X j) ∧
    algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ N * g (X.w j).1 =
      ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e)) ∧
    ∀ n : ℤ, U.C.co x j n = if n + N < 0 then 0 else PowerSeries.coeff (n + N).toNat (∑ e, cs e • DiscPowerSeries X U.rd j (xs e))
end Y1eD

def PositiveComplementSeries : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
    ∃ (N' : ℕ) (jj' : Fin N' → Fin (r + 1)) (yy' : Fin N' → B) (m' : Fin N' → ℕ), (∀ s, ‖yy' s‖ < 1) ∧
      ∃ f0 : ∀ i, U.L i, ∃ x0 ∈ U.C.A, ∃ y0 ∈ U.C.B, U1 x0 ∧ U1 y0 ∧
        (∏ s, U.C.pt (jj s) (yy s) ^ m s) * (∏ s, U.C.pt (jj' s) (yy' s) ^ m' s) = x0 * y0 ∧ IsDiscSeriesOf U x0 f0 ∧
        ∀ i, IsPrincipalDivisorOf (f0 i) ((DiscPointDivisor₃ U jj yy (fun s => (m s : ℤ)) + DiscPointDivisor₃ U jj' yy' (fun s => (m' s : ℤ))) i)

def EffectiveProductOnDiscs : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ c : ℕ, ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ) (jj' : ι' → Fin (r + 1)) (yy' : ι' → B) (m' : ι' → ℤ)
    (h f0 : ∀ i, U.L i) (x0 : U.K), (∀ s, ‖yy s‖ < 1) → (∀ s, ‖yy' s‖ < 1) →
    (∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → Val W' (h i) 1) →
    x0 ∈ U.C.A → IsDiscSeriesOf U x0 f0 → (∀ i, IsPrincipalDivisorOf (f0 i) (DiscPointDivisor₃ U jj' yy' m' i)) →
    (∀ i, IsPrincipalDivisorOf (h i ^ l ^ c * f0 i ^ l ^ c) (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i)) →
    ∃ x1 ∈ U.C.A, IsDiscSeriesOf U x1 (fun i => h i ^ l ^ c * f0 i ^ l ^ c)

def DiscDivisorFactorisation : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℕ) (g : ∀ i, U.L i) (x : U.K), (∀ s, ‖yy s‖ < 1) →
    IsDiscSeriesOf U x g → (∀ i, IsPrincipalDivisorOf (g i) (DiscPointDivisor₃ U jj yy (fun s => (e s : ℤ)) i)) →
    ∃ be ∈ U.C.B, x = (∏ s, U.C.pt (jj s) (yy s) ^ e s) * be

def DiscSeriesAlgebra : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  IsDiscSeriesOf U 1 1 ∧ (∀ x x' g g', IsDiscSeriesOf U x g → IsDiscSeriesOf U x' g' → IsDiscSeriesOf U (x * x') (g * g')) ∧
    ∀ x x' g, IsDiscSeriesOf U x g → IsDiscSeriesOf U x' g → x = x'

def ScalingNearUnitConstant : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (x u be be' : K),
  IsAlgClosed S → x ∈ C.A → U1 u → be ∈ C.B → be' ∈ C.B → be * be' = 1 → x = u * be →
  ∃ la t : S, ‖t‖ = 1 ∧ ‖C.c la * x - C.c t‖ < 1
end PadicSections.G.LocalCurveModels
