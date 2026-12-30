import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LineTransfer
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def GenericRiemannRochConstantSystem : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (m : ℕ) (Em : Set (PoleGeneratorIndex S'.D m → Ω)), (∀ e ∈ Em, ∀ p, b.j (e p) ∈ k.1) →
  (∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ v, x = GeneratorCombination X' m v ∧ ∀ e ∈ Em, ∑ p, e p * v p = 0) →
  ∀ v : PoleGeneratorIndex S'.D m → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) →
    (IsTwistedSectionAtLevel (d := 0) W.C 1 1 m (SeriesGeneratorCombination X' W m v) ↔ ∀ e ∈ Em, ∑ p, S.C.c (b.j (e p)) * v p = 0)
def NonzeroSectionHasDiscOrder : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (T : Set S.K) (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), T ⊆ RationalSeriesSubring₂ S →
  IsLineDatum W.C T ρ t u ν → ∀ (n q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K), (∀ p, v p ∈ RationalSeriesSubring₂ S) → SeriesGeneratorCombination X' W q v ≠ 0 → IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) →
  ∀ j', ∃ o' : ℤ, (∀ i < o', W.C.co (SeriesGeneratorCombination X' W q v * u) j' i = 0) ∧ W.C.co (SeriesGeneratorCombination X' W q v * u) j' o' ≠ 0
end PadicSections.G.LocalCurveModels.Q
