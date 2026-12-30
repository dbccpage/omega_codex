import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def KernelLineTransfer : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν, IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  ∀ (j : Fin (r + 1)) (Ph : Type) [Field Ph] (π : RationalSeriesSubring₂ S →+* Ph), (∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0) → Function.Surjective π →
  ∀ (n n' q G0 : ℕ) (o : ℤ), (∀ p ∈ S'.D.Γ, p.2 < G0) → n + G0 ≤ q → n' + G0 ≤ q → (∀ j', (n : ℤ) + ν j' + G0 ≤ q) → (∀ j', (n' : ℤ) + ν j' + G0 ≤ q) →
  ∀ (E1 E2 : Set (PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S)),
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E1, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₁ u₁ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₁) 0 i = 0) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E2, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₂ u₂ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₂) 0 i = 0) →
  (∀ e ∈ E1, ∀ p, (e p).1 ∈ S.C.A) → (∀ e ∈ E2, ∀ p, (e p).1 ∈ S.C.B) →
  ∀ (m q' q'' : ℕ) (E1' E2' : Set (PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S)) (Em : Set (PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S))
    (μ : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → RationalSeriesSubring₂ S) (μ' : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → RationalSeriesSubring₂ S),
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E1', ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel W.C t₁ u₁ n' (SeriesGeneratorCombination X' W q fun p => (v p).1)) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E2', ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel W.C t₂ u₂ n' (SeriesGeneratorCombination X' W q fun p => (v p).1)) →
  (∀ e ∈ E1', ∀ p, (e p).1 ∈ S.C.A) → (∀ e ∈ E2', ∀ p, (e p).1 ∈ S.C.B) →
  (∀ v : PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S, (∀ e ∈ Em, ∑ p, e p * v p = 0) ↔ IsTwistedSectionAtLevel (d := 0) W.C 1 1 m (SeriesGeneratorCombination X' W m fun p => (v p).1)) →
  (∀ a b, W.ψ (X'.ex (PoleGenerator X' m a)) * W.ψ (X'.ex (PoleGenerator X' q b)) = SeriesGeneratorCombination X' W q'' fun c => (μ a b c).1) →
  (∀ a b, W.ψ (X'.ex (PoleGenerator X' q a)) * W.ψ (X'.ex (PoleGenerator X' q' b)) = SeriesGeneratorCombination X' W q'' fun c => (μ' a b c).1) →
  ∀ s₁ : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (fun p => π (s₁ p)) ≠ 0 → SystemKernel₂ π E1 = {w | ∃ a : Ph, w = a • fun p => π (s₁ p)} →
  ∃ y' : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (fun p => π (y' p)) ≠ 0 ∧ SystemKernel₂ π E2 = {w | ∃ a : Ph, w = a • fun p => π (y' p)} ∧
    (∀ j' (o' : ℤ), (∀ i < o', ∀ n'', S.C.co (W.C.co (SeriesGeneratorCombination X' W q (fun p => (y' p).1) * u₂) j' i) j n'' = 0) ↔
      ∀ i < o', ∀ n'', S.C.co (W.C.co (SeriesGeneratorCombination X' W q (fun p => (s₁ p).1) * u₁) j' i) j n'' = 0) ∧
    KernelTransporter π Em E1' μ μ' (fun p => π (s₁ p)) = KernelTransporter π Em E2' μ μ' (fun p => π (y' p))
def NonzeroKernelTransfer : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (d d' : ℕ) (t₁ : Fin (d + 1) → W.K) (t₂ : Fin (d' + 1) → W.K) u₁ u₂ ν, IsJoinedLineData W t₁ t₂ u₁ u₂ ν →
  ∀ (j : Fin (r + 1)) (Ph : Type) [Field Ph] (π : RationalSeriesSubring₂ S →+* Ph), (∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0) → Function.Surjective π →
  ∀ (n n' q G0 : ℕ) (o : ℤ), (∀ p ∈ S'.D.Γ, p.2 < G0) → n + G0 ≤ q → n' + G0 ≤ q → (∀ j', (n : ℤ) + ν j' + G0 ≤ q) → (∀ j', (n' : ℤ) + ν j' + G0 ≤ q) →
  ∀ (E1 E2 : Set (PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S)),
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E1, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₁ u₁ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₁) 0 i = 0) →
  (∀ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S, (∀ e ∈ E2, ∑ p, e p * v p = 0) ↔
    IsTwistedSectionAtLevel W.C t₂ u₂ n (SeriesGeneratorCombination X' W q fun p => (v p).1) ∧ ∀ i < o, W.C.co (SeriesGeneratorCombination X' W q (fun p => (v p).1) * u₂) 0 i = 0) →
  (∀ e ∈ E1, ∀ p, (e p).1 ∈ S.C.A) → (∀ e ∈ E2, ∀ p, (e p).1 ∈ S.C.B) →
  (∃ w ∈ SystemKernel₂ π E2, w ≠ 0) → ∃ w ∈ SystemKernel₂ π E1, w ≠ 0
def GeneratorSpanPoleBound : Prop := ∀ (l f r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
  ∀ p, ExpansionIsSectionAtLevel X' (q + G0) (PoleGenerator X' q p)
end PadicSections.G.LocalCurveModels.Q
