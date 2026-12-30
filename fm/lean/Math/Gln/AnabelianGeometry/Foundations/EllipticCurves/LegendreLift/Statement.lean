import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def LegendreLiftExists : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∃ x' y' e, ‖x' - X.ex x‖ ≤ ρ ∧ ‖y' - X.ex y‖ ≤ ρ ∧ IsModelMapWithOrders E S x' y' e

def ChordMapOnCovers : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ), IsAlgClosed S → 0 ≤ ρ₀ → ρ₀ < 1 → ‖(2 : S)‖ = 1 → ‖la‖ = 1 → ‖la - 1‖ = 1 →
    x ∈ C.A → y ∈ C.A → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → y ^ 2 = x * (x - 1) * (x - C.c la) →
    (∀ j (n : ℤ), n < -(2 * e j : ℤ) → ‖C.co x j n‖ ≤ ρ₀) → (∀ j (n : ℤ), n < -(3 * e j : ℤ) → ‖C.co y j n‖ ≤ ρ₀) →
    (∀ j, 0 < e j → ‖C.co x j (-(2 * e j : ℤ))‖ = 1) →
    ∃ φ : Pt la → C.toCe.Q,
      (∀ p ∈ NearOriginSubgroup la 1, φ p ∈ C.toCe.G 1 ∧ (∀ δ, 0 ≤ δ → p ∈ NearOriginSubgroup la δ → φ p ∈ C.toCe.G (max δ ρ₀)) ∧
        ∀ p' ∈ NearOriginSubgroup la 1, φ (p + p') - φ p - φ p' ∈ C.toCe.G ρ₀) ∧
      ∀ (p₀ p₁ : Pt la) x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → ‖x₀‖ ≤ 1 → (∀ j, e j = 0 → ‖x₀ - C.co x j 0‖ = 1) →
        ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
        φ (p₁ - p₀) + C.toCe.cl (1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * Ring.inverse (x - C.c x₀)) ∈ C.toCe.G ρ₀

def CoverMapCommutesFrobenius : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z),
  IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' → ∀ z, S.V.π (J' z) = J' (E.V.π z)

def TiltCoverMapIsPullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ z n, U.mu (J' z) n = Pi.single i (pl _ (U.up i u) (Y.β z n))

end PadicSections.G.LocalCurveModels
