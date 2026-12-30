import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.GenericRiemannRochSpace
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def SectionDiscOrderBounded : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (T : Set S.K) (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), T ⊆ RationalSeriesSubring₂ S →
  IsLineDatum W.C T ρ t u ν → ∀ n q : ℕ, ∃ o₀ : ℤ, ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) →
    (∀ i < o₀, W.C.co (SeriesGeneratorCombination X' W q v * u) 0 i = 0) → v = 0
end PadicSections.G.LocalCurveModels.Q
