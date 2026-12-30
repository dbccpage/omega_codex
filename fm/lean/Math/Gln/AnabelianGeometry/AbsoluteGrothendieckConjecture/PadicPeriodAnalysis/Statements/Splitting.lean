import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def polynomialOperatorApplyVector {n : ℕ} (P : Polynomial C')
    (T : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C'))
    (w : Fin n → MvPowerSeries (Fin g) C') : Fin n → MvPowerSeries (Fin g) C' :=
  P.sum fun k a => (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • T^[k] w

def shiftedConnection (B : polydiscConnectionBundle p C' g act d) (x : C') (w : Fin B.n → MvPowerSeries (Fin g) C') :
    Fin B.n → MvPowerSeries (Fin g) C' :=
  B.na w - (MvPowerSeries.C x : MvPowerSeries (Fin g) C') • w

def slowGrowthSections (B : polydiscConnectionBundle p C' g act d) (x : C') (r : ℝ) :
    Set (Fin B.n → MvPowerSeries (Fin g) C') :=
  {w | w ∈ idempotentBundleSections (B.e r) r ∧ ∀ s : ℝ, (p : ℝ) < s → ∃ K : ℝ, ∀ k : ℕ,
    vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k}

def baseFieldGroupSetting (p : ℕ) (C' : Type*) [NontriviallyNormedField C'] (G : Type*) [Group G]
    [TopologicalSpace G] : Prop :=
  p.Prime ∧ CompleteSpace C' ∧ IsAlgClosed C' ∧ CharZero C' ∧ ‖(p : C')‖ = (p : ℝ)⁻¹ ∧
    IsTopologicalGroup G

def splitsByClasses (B : polydiscConnectionBundle p C' g act d) : Prop :=
  ∃ X : Finset C', (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (p : ℝ) < ‖x - y‖) ∧
  ∃ E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'),
    (∀ r ∈ admissibleNormRadii C' p, ∀ x ∈ X,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius C' g r) ∧ E x r * E x r = E x r ∧
      B.e r * E x r = E x r ∧ E x r * B.e r = E x r ∧
      (∀ y ∈ X, y ≠ x → E x r * E y r = 0) ∧
      (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E x r).mulVec w = w) ↔ w ∈ slowGrowthSections B x r) ∧
      (∀ ε : ℝ, 0 < ε → ∃ P : Polynomial C', ∀ w ∈ idempotentBundleSections (B.e r) r,
        vectorGaussNorm r ((E x r).mulVec w - polynomialOperatorApplyVector P B.na w) ≤ ε * vectorGaussNorm r w)) ∧
    (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ x ∈ X,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii C' p, ∑ x ∈ X, E x r = B.e r) ∧
    (∀ r ∈ admissibleNormRadii C' p, ∀ y : C', (∀ x ∈ X, (p : ℝ) < ‖y - x‖) →
      ∀ w ∈ slowGrowthSections B y r, w = 0)

def classSplittingTheorem : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (la0 : ℝ),
        isAdmissibleBundleFactor B → connectionSplittingBound B la0 → splitsByClasses B

def normalizedShiftedConnection (B : polydiscConnectionBundle p C' g act d) (x la' : C') (w : Fin B.n → MvPowerSeries (Fin g) C') :
    Fin B.n → MvPowerSeries (Fin g) C' :=
  (MvPowerSeries.C la'⁻¹ : MvPowerSeries (Fin g) C') • shiftedConnection B x w

def charPolyBoundTheorem : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
    ∀ m : ℕ, ∃ ε' : C', (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ε'‖ ∧ ‖ε'‖ < 1 ∧
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), B.m = m → isAdmissibleBundleFactor B →
      ∀ x la' : C', (p : ℝ) < ‖la'‖ →
        (∀ r ∈ admissibleNormRadii C' p, ∃ s : ℝ, s < ‖la'‖ ∧ ∃ K : ℝ, ∀ w ∈ idempotentBundleSections (B.e r) r,
          ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection B x)^[k] w) ≤ K * s ^ k * vectorGaussNorm r w) →
        ∃ P₀ : Polynomial C', P₀.Monic ∧ P₀.natDegree = m ∧ (∀ i, ‖P₀.coeff i‖ ≤ 1) ∧
          ∀ r ∈ admissibleNormRadii C' p, ∃ No : Set (Fin B.n → MvPowerSeries (Fin g) C'),
            No ⊆ idempotentBundleSections (B.e r) r ∧
            (0 : Fin B.n → MvPowerSeries (Fin g) C') ∈ No ∧
            (∀ w ∈ No, ∀ w' ∈ No, w + w' ∈ No) ∧
            (∀ f ∈ tateAlgebraEqualRadius C' g r, polyradiusGaussNorm (fun _ : Fin g => r) f ≤ 1 →
              ∀ w ∈ No, f • w ∈ No) ∧
            (∃ K : ℝ, ∀ w ∈ No, vectorGaussNorm r w ≤ K) ∧
            (∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r w ≤ δ → w ∈ No) ∧
            (∀ w ∈ No, normalizedShiftedConnection B x la' w ∈ No) ∧
            (∀ w ∈ No, ∃ w' ∈ No, polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w =
              (MvPowerSeries.C ε' : MvPowerSeries (Fin g) C') • w')

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split
