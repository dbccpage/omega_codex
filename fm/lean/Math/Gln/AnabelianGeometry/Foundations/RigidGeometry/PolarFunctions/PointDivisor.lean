import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisor
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.PositiveRelations
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y0bF
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

def DiscPointDivisor₂ {B : Type} [Field B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] (Q : ∀ j, B → HPlace B (L (X.w j).1))
    {ι : Type} [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (e : ι → ℤ) : ∀ i, HDiv B (L i) :=
  ∑ s, e s • Pi.single (X.w (jj s)).1 (Finsupp.single (Q (jj s) (yy s)) 1 - Finsupp.single (Q (jj s) 0) 1)

def IsSeriesOfFunction {B : Type} [NormedField B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (rd : ℂ_[l] → B) {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart S.D B K) (x : K) (g : ∀ i, L i) : Prop :=
  ∀ j, ∃ (N q : ℕ) (cs : Fin q → B) (xs : Fin q → F), (∀ e, xs e ∈ DiscRegularFunctions X j) ∧
    algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ N * g (X.w j).1 =
      ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs e)) ∧
    ∀ n : ℤ, C.co x j n = if n + N < 0 then 0 else PowerSeries.coeff (n + N).toNat (∑ e, cs e • DiscPowerSeries X rd j (xs e))
end Y0bF

def FunctionOfPositiveRelation : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ C.A, ∀ y0 ∈ C.B, U1 x0 → U1 y0 → ∏ s, C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∃ f0 : ∀ i, L i, IsSeriesOfFunction X L rd C x0 f0 ∧ ∀ i, IsPrincipalDivisorOf (f0 i) (DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i)

def FunctionOfPositiveRelationMu : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), ∀ (U : TiltedModelCover X Y),
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ U.C.A, ∀ y0 ∈ U.C.B, U1 x0 → U1 y0 → ∏ s, U.C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∃ f0 : ∀ i, U.L i, IsDiscSeriesOf U x0 f0 ∧ ∀ i, IsPrincipalDivisorOf (f0 i) (DiscPointDivisor₃ U jj yy (fun s => (m s : ℤ)) i)

theorem function_of_positive_relation_mu_of (h : FunctionOfPositiveRelation) : FunctionOfPositiveRelationMu := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U ι _ jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
  exact h l f r k ρ R Ω κ F B P b a ε E Y M τ S X U.L U.xt.1 U.rd U.K U.C U.xt.2.1 U.xt.2.2.1 U.Q (fun j z hz => (U.pt j z hz).2)
    ι jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
end PadicSections.G.LocalCurveModels
