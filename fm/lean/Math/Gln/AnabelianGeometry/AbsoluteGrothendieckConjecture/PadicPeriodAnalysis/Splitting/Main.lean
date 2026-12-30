import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def isPieceDecompositionData (B : polydiscConnectionBundle p C' g act d) (ι : Type) [Fintype ι] (X : ι → C')
    (E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')) : Prop :=
  (∀ r ∈ admissibleNormRadii C' p, ∀ i,
    (∀ a b, E i r a b ∈ tateAlgebraEqualRadius C' g r) ∧ E i r * E i r = E i r ∧
    B.e r * E i r = E i r ∧ E i r * B.e r = E i r ∧
    (∀ j, j ≠ i → E i r * E j r = 0) ∧
    (∀ w ∈ idempotentBundleSections (B.e r) r, (E i r).mulVec w = w → w ∈ sectionsOfGrowthLe B (X i) p r) ∧
    (∀ w ∈ idempotentBundleSections (B.e r) r, (E i r).mulVec w = w → (E i r).mulVec (B.na w) = B.na w)) ∧
  (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ i,
    E i r * E i r' = E i r' ∧ E i r' * E i r = E i r) ∧
  (∀ r ∈ admissibleNormRadii C' p, ∑ i, E i r = B.e r)

def hasPieceDecomposition (B : polydiscConnectionBundle p C' g act d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : ι → C')
    (E : ι → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')),
    isPieceDecompositionData B ι X E

def splittingInduction : Prop :=
  charPolyBoundTheorem →
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (la0 : ℝ),
        isAdmissibleBundleFactor B → connectionSplittingBound B la0 → hasPieceDecomposition B

def classSplittingOfPieces : Prop :=
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d), hasPieceDecomposition B → splitsByClasses B

theorem classSplittingTheorem_of (hCP : charPolyBoundTheorem) (hL : splittingInduction) (hA : classSplittingOfPieces) :
    classSplittingTheorem := by
  intro p C' _ _ g G _ _ actC act d hb hS hI B la0 hSB hbd
  exact hA p C' g G actC act d hb hS B (hL hCP p C' g G actC act d hb hS hI B la0 hSB hbd)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
