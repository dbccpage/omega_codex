import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g n : ℕ}

def matrixOfProjector (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C'))
    (π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C') :=
  Matrix.of fun i j => π (fun k => e k j) i

def isSectionProjector (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (r : ℝ)
    (π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')) : Prop :=
  (∀ w ∈ idempotentBundleSections e r, π w ∈ idempotentBundleSections e r) ∧
  (∀ w ∈ idempotentBundleSections e r, ∀ w' ∈ idempotentBundleSections e r, π (w + w') = π w + π w') ∧
  (∀ f ∈ tateAlgebraEqualRadius C' g r, ∀ w ∈ idempotentBundleSections e r, π (f • w) = f • π w) ∧
  (∀ w ∈ idempotentBundleSections e r, π (π w) = π w)

def matrixOfProjectorSpec : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g n : ℕ) (r : ℝ), 0 < r →
  ∀ (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')),
    (∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) → e * e = e →
  ∀ π, isSectionProjector e r π →
    (∀ i j, matrixOfProjector e π i j ∈ tateAlgebraEqualRadius C' g r) ∧
    (∀ w ∈ idempotentBundleSections e r, (matrixOfProjector e π).mulVec w = π w) ∧
    matrixOfProjector e π * matrixOfProjector e π = matrixOfProjector e π ∧
    e * matrixOfProjector e π = matrixOfProjector e π ∧ matrixOfProjector e π * e = matrixOfProjector e π

def matrixOfProjectorOrthogonalSum : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g n : ℕ) (r : ℝ), 0 < r →
  ∀ (e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')),
    (∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) → e * e = e →
  ∀ {ι : Type} (s : Finset ι) (π : ι → (Fin n → MvPowerSeries (Fin g) C') →
      (Fin n → MvPowerSeries (Fin g) C')), (∀ b ∈ s, isSectionProjector e r (π b)) →
    (∀ b ∈ s, ∀ b' ∈ s, (∀ w ∈ idempotentBundleSections e r, π b (π b' w) = 0) →
      matrixOfProjector e (π b) * matrixOfProjector e (π b') = 0) ∧
    ((∀ w ∈ idempotentBundleSections e r, ∑ b ∈ s, π b w = w) → ∑ b ∈ s, matrixOfProjector e (π b) = e)

def matrixOfProjectorRestriction : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g n : ℕ) (r r' : ℝ), 0 < r' →
    r' ≤ r →
  ∀ (e e' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')),
    (∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) → e * e = e →
    (∀ i j, e' i j ∈ tateAlgebraEqualRadius C' g r') → e' * e' = e' → e * e' = e' → e' * e = e →
  ∀ π π', isSectionProjector e r π → isSectionProjector e' r' π' → (∀ w ∈ idempotentBundleSections e r, π' w = π w) →
    matrixOfProjector e π * matrixOfProjector e' π' = matrixOfProjector e' π' ∧
      matrixOfProjector e' π' * matrixOfProjector e π = matrixOfProjector e π

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
