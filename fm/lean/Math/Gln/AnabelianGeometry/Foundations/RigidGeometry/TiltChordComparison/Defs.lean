import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ToIntegerSubring {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} (c : ℂ_[l]) : IntegerSubring₃ k := if h : c ∈ IntegerSubring₃ k then ⟨c, h⟩ else 0

def TiltSeries {l r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {B K' K : Type} [NormedField B] [NormedCommRing K']
    [NormedCommRing K] (C' : PolarGapLaurentChart D B K') (C : PolarGapLaurentChart D ℂ_[l] K) (x : K) : K' :=
  C'.of fun j n => C'.ι (ToIntegerSubring (C.co x j n))

def IsExactChordMap {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (φ : Pt la → C.toCe.Q) : Prop :=
  (∀ p ∈ NearOriginSubgroup la 1, φ p ∈ C.toCe.G 1 ∧ (∀ δ, 0 ≤ δ → p ∈ NearOriginSubgroup la δ → φ p ∈ C.toCe.G (max δ 0)) ∧
      ∀ p' ∈ NearOriginSubgroup la 1, φ (p + p') - φ p - φ p' ∈ C.toCe.G 0) ∧
    ∀ (p₀ p₁ : Pt la) x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → ‖x₀‖ ≤ 1 → (∀ j, e j = 0 → ‖x₀ - C.co x j 0‖ = 1) →
      ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
      φ (p₁ - p₀) + C.toCe.cl (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * Ring.inverse (x - C.c x₀)) ∈ C.toCe.G 0

def TiltSeriesChordHypotheses₂ : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  IsAlgClosed B ∧ ‖(2 : B)‖ = 1 ∧ ‖algebraMap κ B a‖ = 1 ∧ ‖algebraMap κ B a - 1‖ = 1 ∧
  TiltSeries U.C S.C x' ∈ U.C.A ∧ TiltSeries U.C S.C y' ∈ U.C.A ∧ ‖TiltSeries U.C S.C x'‖ ≤ 1 ∧ ‖TiltSeries U.C S.C y'‖ ≤ 1 ∧
  TiltSeries U.C S.C y' ^ 2 = TiltSeries U.C S.C x' * (TiltSeries U.C S.C x' - 1) * (TiltSeries U.C S.C x' - U.C.c (algebraMap κ B a)) ∧
  (∀ j (n : ℤ), n < -(2 * e j : ℤ) → ‖U.C.co (TiltSeries U.C S.C x') j n‖ ≤ 0) ∧
  (∀ j (n : ℤ), n < -(3 * e j : ℤ) → ‖U.C.co (TiltSeries U.C S.C y') j n‖ ≤ 0) ∧
  ∀ j, 0 < e j → ‖U.C.co (TiltSeries U.C S.C x') j (-(2 * e j : ℤ))‖ = 1

def CoverMapIsTiltChordMap : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z n, ((U.ψ (J' z)).1 n : U.C.toCe.Q) = φ (Y.β z n)

def ChordMapIsPullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z n (h : φ (Y.β z n) ∈ U.C.toCe.G 1), U.m ⟨φ (Y.β z n), h⟩ = Pi.single i (pl _ (U.up i u) (Y.β z n))

end PadicSections.G.LocalCurveModels
