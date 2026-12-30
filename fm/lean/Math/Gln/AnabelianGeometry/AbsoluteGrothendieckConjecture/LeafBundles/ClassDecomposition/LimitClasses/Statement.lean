import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def congrModDisc (S : W4Base p Cp G) (μ : ℝ) (x y : Cp) : Prop :=
  ∃ a ∈ leafClassLattice S, ‖x - y - a‖ ≤ μ

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def shiftedLeafConnection (N : leafBundle S L Y) (y : Cp) (w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) :
    Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
  N.B.na w - (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • w

def sectionGrowthLe (N : leafBundle S L Y) (r : ℝ) (y : Cp) (t : ℝ)
    (w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) : Prop :=
  ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ, vectorGaussNorm r ((shiftedLeafConnection N y)^[k] w) ≤ K * s ^ k

def imageGeneratedBy (N : leafBundle S L Y) (Ex : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (r : ℝ) (P : (Fin N.B.n → MvPowerSeries (Fin S.g) Cp) → Prop) : Prop :=
  ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
    (∀ j, ws j ∈ subbundleSections N Ex r ∧ P (ws j)) ∧
    ∀ w ∈ subbundleSections N Ex r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • ws j

def isLevelDecomposition (N : leafBundle S L Y) (μ : ℝ) (X : Finset Cp)
    (F : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ congrModDisc S μ x y) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X,
      (∀ i j, F x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ F x r * F x r = F x r ∧
      N.B.e r * F x r = F x r ∧ F x r * N.B.e r = F x r ∧
      (∀ y ∈ X, y ≠ x → F x r * F y r = 0) ∧ F x r ≠ 0 ∧
      (∀ w ∈ subbundleSections N (F x r) r, N.B.na w ∈ subbundleSections N (F x r) r)) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ X,
      F x r * F x r' = F x r' ∧ F x r' * F x r = F x r) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ X, F x r = N.B.e r) ∧
  (∀ x ∈ X, ∀ y : Cp, congrModDisc S μ y x → ∀ r ∈ admissibleNormRadii Cp p,
      imageGeneratedBy N (F x r) r (sectionGrowthLe N r y μ)) ∧
  (∀ σ : N.H, ∀ x ∈ X, ∃ x' ∈ X, congrModDisc S μ (chiTwistedAction S σ x) x' ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (F x r) r, N.B.ρ σ w ∈ subbundleSections N (F x' r) r)

open scoped Classical in
def hasLevelTower (N : leafBundle S L Y) : Prop :=
  ∃ (μ : ℕ → ℝ) (X : ℕ → Finset Cp)
    (F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)),
    (∀ j, 0 < μ j) ∧ Antitone μ ∧ Filter.Tendsto μ Filter.atTop (nhds 0) ∧
    (∀ j, isLevelDecomposition N (μ j) (X j) (F j)) ∧
    (∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j,
      F j x r = ∑ x' ∈ (X (j + 1)).filter (fun x' => congrModDisc S (μ j) x' x), F (j + 1) x' r)

def horizontalGeneration (N : leafBundle S L Y) : Prop :=
  ∀ (Ex : ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (y : Cp),
    (∀ r ∈ admissibleNormRadii Cp p,
      (∀ i j, Ex r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ Ex r * Ex r = Ex r ∧
      N.B.e r * Ex r = Ex r ∧ Ex r * N.B.e r = Ex r ∧
      (∀ w ∈ subbundleSections N (Ex r) r, N.B.na w ∈ subbundleSections N (Ex r) r)) →
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r →
      Ex r * Ex r' = Ex r' ∧ Ex r' * Ex r = Ex r) →
    (∀ t : ℝ, 0 < t → ∀ r ∈ admissibleNormRadii Cp p, imageGeneratedBy N (Ex r) r (sectionGrowthLe N r y t)) →
    ∀ r ∈ admissibleNormRadii Cp p, imageGeneratedBy N (Ex r) r
      (fun w => N.B.na w = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • w)

end

def imageClosedAddSubgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    (0 : Cp) ∈ leafClassLattice S ∧ (∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) ∧
    (∀ σ : G, ∀ a ∈ leafClassLattice S, chiTwistedAction S σ a ∈ leafClassLattice S) ∧ IsClosed (leafClassLattice S)

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
