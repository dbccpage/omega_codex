import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

def descentStepDecomposition : Prop :=
  charPolyBoundTheorem →
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
    ∀ m : ℕ, 0 < m → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), B.m = m → isAdmissibleBundleFactor B →
      ∀ (x : C') (L : ℝ), (p : ℝ) < L →
        (∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B x L r) →
        ∃ (t : ℝ) (R : Finset C') (y : C' → C')
          (E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')),
          0 < t ∧ t ≤ q * L ∧
          (∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R,
            (∀ i j, E b r i j ∈ tateAlgebraEqualRadius C' g r) ∧ E b r * E b r = E b r ∧
            B.e r * E b r = E b r ∧ E b r * B.e r = E b r ∧
            (∀ b' ∈ R, b' ≠ b → E b r * E b' r = 0) ∧
            (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E b r).mulVec w = w) ↔
              w ∈ sectionsOfGrowthLe B (y b) t r)) ∧
          (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ b ∈ R,
            E b r * E b r' = E b r' ∧ E b r' * E b r = E b r) ∧
          (∀ r ∈ admissibleNormRadii C' p, ∑ b ∈ R, E b r = B.e r)

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
