import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.Defs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.BasePoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.SmallTranslation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.UnitValues
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.QuadraticIdentity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def SeriesHasRootInOpenDisc : Prop := ∀ (S : Type) [NormedField S], IsUltrametricDist S → CompleteSpace S → IsAlgClosed S →
  ∀ (g : ℕ → S) (e : ℕ), 0 < e → (∀ n, ‖g n‖ ≤ 1) → ‖g e‖ = 1 → (∀ n < e, ‖g n‖ < 1) →
    ∃ z : S, ‖z‖ < 1 ∧ HasSum (fun n => g n * z ^ n) 0

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

def ChordNumerator (x y : K) (x₀ y₀ x₁ y₁ : S) : K := x - C.c x₀ - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀)

def IsChordRootData (x y : K) (e : Fin (r + 1) → ℕ) (x₀ y₀ x₁ y₁ : S) (s : Fin (r + 1) × S →₀ ℕ) : Prop :=
  (∀ q ∈ s.support, ‖q.2‖ < 1 ∧ 0 < e q.1) ∧ (∀ j, ∑ q ∈ s.support.filter (fun q => q.1 = j), s q = e j) ∧
  ∀ j, 0 < e j → ∃ g : ℕ → S, (∀ n, ‖g n‖ ≤ 1) ∧
    PowerSeries.mk (fun n : ℕ => C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j ((n : ℤ) - 3 * e j)) =
      (∏ q ∈ s.support.filter (fun q => q.1 = j), (PowerSeries.X - algebraMap S (PowerSeries S) q.2) ^ s q) * PowerSeries.mk g
end D

def ChordClassEqSumOfZeros : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ), ChordMapHypotheses C la x y e 0 → ∀ (x₀ y₀ x₁ y₁ : S), IsChordBasePoint C x e x₀ y₀ →
  ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → x₁ ≠ x₀ → ∃ s : Fin (r + 1) × S →₀ ℕ, IsChordRootData C x y e x₀ y₀ x₁ y₁ s ∧
    C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) = s.sum fun q m => (m : ℤ) • C.toCe.cl (C.pt q.1 q.2)

def ChordZerosGivePullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) i u (x y : F), x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' →
  ∀ (p₀ p₁ : Pt (algebraMap κ B a)) (x₀ y₀ x₁ y₁ : B), HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ →
    IsChordBasePoint U.C (TiltSeries U.C S.C x') e x₀ y₀ → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → p₁ ≠ p₀ →
  ∀ s : Fin (r + 1) × B →₀ ℕ, IsChordRootData U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e x₀ y₀ x₁ y₁ s →
    (s.sum fun q m => (m : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (df (U.Q q.1 q.2) (U.Q q.1 0))) =
      Pi.single (M := fun i' => Pic B (U.L i')) i (pl _ (U.up i u) (p₀ - p₁))

end PadicSections.G.LocalCurveModels
