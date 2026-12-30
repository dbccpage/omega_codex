import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.NonzeroClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LargerDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.PartitionOfIdempotent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.DirectImageSplitting

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

def levelDiscRadius (Y : leafFunctionData S L) (j : ℕ) : ℝ := (p : ℝ) * ‖(p : Cp) ^ j * Y.cs‖

theorem levelDiscRadius_nonneg (Y : leafFunctionData S L) (j : ℕ) : 0 ≤ levelDiscRadius Y j :=
  mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

variable {Y : leafFunctionData S L}

open scoped Classical in
def levelClasses (Y : leafFunctionData S L) (j : ℕ) (XP : Finset Cp) : Finset Cp :=
  latticeDiscClassReps S (levelDiscRadius Y j) (levelDiscRadius_nonneg Y j) (XP.image fun x => (p : Cp) ^ j * Y.cs * x)

def levelSplittingDatum (N : leafBundle S L Y) (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H)
    (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp))
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (XP : Finset Cp)
    (EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  IsOpen (H' : Set G) ∧ (∀ σ f, act' σ f = Y.act σ f) ∧
    P.m = N.B.m * p ^ (j * S.h) ∧ isAdmissibleBundleFactor P ∧ (∃ la0 : ℝ, connectionSplittingBound P la0) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w : Fin P.n → MvPowerSeries (Fin S.g) Cp,
      w ∈ idempotentBundleSections (P.e r) r ↔ ((∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧
        (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j (w ∘ eqv.symm)) = sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.na w ∘ eqv.symm) =
        (MvPowerSeries.C (((p : Cp) ^ j * Y.cs)⁻¹) : MvPowerSeries (Fin S.g) Cp) •
          N.B.na (sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    (∀ r ∈ admissibleNormRadii Cp p, Y.rho L.n0 ≤ r → ∀ σ : H', ∀ w ∈ idempotentBundleSections (P.e r) r,
      sectionFromDirectImage Y j (P.ρ σ w ∘ eqv.symm) = N.B.ρ ⟨σ, hH σ.2⟩ (sectionFromDirectImage Y j (w ∘ eqv.symm))) ∧
    splittingConclusions P XP EP

def linearLevelIsDecomposition (N : leafBundle S L Y) : Prop :=
  W4Norm S → ∀ (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H) (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp))
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (XP : Finset Cp)
    (EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)),
    levelSplittingDatum N j H' hH act' P eqv XP EP → classSumsLinear N P eqv XP EP (levelDiscRadius Y j) →
    isWeakLevelDecomposition N (levelDiscRadius Y j) (levelClasses Y j XP) (levelClassProjector N j eqv XP EP (levelDiscRadius Y j))

def levelClassSumsLinear (N : leafBundle S L Y) : Prop :=
  W4Norm S → ∀ (j : ℕ) (H' : Subgroup G) (hH : H' ≤ N.H) (act' : G →* RingAut (MvPowerSeries (Fin S.g) Cp))
    (P : polydiscConnectionBundle p Cp S.g (fun (σ : H') f => act' σ f) (vectorFieldDerivation Y.gc))
    (eqv : Fin P.n ≃ Fin N.B.n × (Fin S.h → Fin (p ^ j))) (XP : Finset Cp)
    (EP : Cp → ℝ → Matrix (Fin P.n) (Fin P.n) (MvPowerSeries (Fin S.g) Cp)),
    levelSplittingDatum N j H' hH act' P eqv XP EP → classSumsLinear N P eqv XP EP (levelDiscRadius Y j)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
