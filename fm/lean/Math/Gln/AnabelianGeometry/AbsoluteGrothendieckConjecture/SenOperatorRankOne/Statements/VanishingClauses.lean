import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase

namespace AbsoluteGrothendieck.SenOperatorRankOne.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def transverseVariableIdeal (S : W4Base p Cp G) (n : ℕ) : Set S.Ainf :=
  {z | ∃ m : Fin S.e → S.Ainf, (∀ l, m l ∈ S.A n ⊤) ∧
    z = ∑ l, S.mono 0 (MvPowerSeries.X (Fin.succ l)) * m l}

def vanishesOnLeaf {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)
    (f : MvPowerSeries (Fin S.g) Cp) : Prop :=
  ∀ n, L.n0 ≤ n → Y.jt n f ∈ transverseVariableIdeal S n

def vectorVanishesOnLeaf {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {k : ℕ}
    (w : Fin k → MvPowerSeries (Fin S.g) Cp) : Prop :=
  ∀ i, vanishesOnLeaf Y (w i)

def leafEigenfunctionExponent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S → S.sDom →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (f : MvPowerSeries (Fin S.g) Cp) (y : Cp),
      (∀ r ∈ admissibleNormRadii Cp p, f ∈ tateAlgebraEqualRadius Cp S.g r) →
      ¬ vanishesOnLeaf Y f →
      vanishesOnLeaf Y (Y.ds f - MvPowerSeries.C y * f) →
      ∃ a ∈ S.lat 0, y = S.be a ∧ ∃ c : Cp, c ≠ 0 ∧
        vanishesOnLeaf Y (f - MvPowerSeries.C c * Y.ua a)

def leafEigenfunctionExponentAtLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L)
    (n : ℕ) (F : S.Ainf) (y : Cp),
      F ∈ S.A n ⊤ → F ∉ transverseVariableIdeal S n →
      Y.dA n F - S.mono 0 (MvPowerSeries.C y) * F ∈ transverseVariableIdeal S n →
      ∃ b ∈ S.lat n, ‖y - (p : Cp) ^ n * S.be b‖ < (p : ℝ) ^ (-(n : ℤ)) * expConvergenceRadius p / ‖S.vr‖

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def leafClassDecomposition (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ) : Prop :=
  (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) ∧
  (∀ x ∈ XX, 0 < mx x) ∧ ∑ x ∈ XX, mx x = N.B.m ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ XX,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ E x r * E x r = E x r ∧
      N.B.e r * E x r = E x r ∧ E x r * N.B.e r = E x r ∧
      (∀ y ∈ XX, y ≠ x → E x r * E y r = 0) ∧
      (E x r).trace = (mx x : MvPowerSeries (Fin S.g) Cp) ∧
      (∀ w ∈ subbundleSections N (E x r) r, N.B.na w ∈ subbundleSections N (E x r) r)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ XX,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ XX, E x r = N.B.e r) ∧
    (∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ r ∈ admissibleNormRadii Cp p,
      ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
        (∀ j, ws j ∈ subbundleSections N (E x r) r ∧
          N.B.na (ws j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • ws j) ∧
        ∀ w ∈ subbundleSections N (E x r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
          (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • ws j) ∧
    (∀ σ : N.H, ∀ x ∈ XX, ∃ x' ∈ XX, chiTwistedAction S σ x - x' ∈ leafClassLattice S ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (E x r) r,
        N.B.ρ σ w ∈ subbundleSections N (E x' r) r) ∧
    leafDecompositionConnectionProperty N XX E

def leafDecompositionIffExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L)
    (N : leafBundle S L Y),
    leafBundleDecomposes N ↔ ∃ XX E mx, leafClassDecomposition N XX E mx

def leafEigensectionLiesInClass (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  ∀ (v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp) (y : Cp),
    (∀ r ∈ admissibleNormRadii Cp p, v ∈ idempotentBundleSections (N.B.e r) r) →
    ¬ vectorVanishesOnLeaf Y v →
    vectorVanishesOnLeaf Y (N.B.na v - (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • v) →
    ∃ x ∈ XX, y - x ∈ leafClassLattice S ∧
      (∀ r ∈ admissibleNormRadii Cp p, vectorVanishesOnLeaf Y ((E x r).mulVec v - v)) ∧
      ∀ x' ∈ XX, x' ≠ x → ∀ r ∈ admissibleNormRadii Cp p, vectorVanishesOnLeaf Y ((E x' r).mulVec v)

def leafEigensectionClassCorollary : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S → S.sDom →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (N : leafBundle S L Y) (XX : Finset Cp)
      (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ),
      leafClassDecomposition N XX E mx → leafEigensectionLiesInClass N XX E

def leafClassStabilizerOpen (N : leafBundle S L Y) (x : Cp) : Prop :=
  ∃ K : Subgroup N.H, (∀ σ : N.H, σ ∈ K ↔ chiTwistedAction S σ x - x ∈ leafClassLattice S) ∧
    IsOpen (K : Set N.H) ∧ K.FiniteIndex ∧ K.index ≤ N.B.m ∧
    ∃ P : N.H → padicRationalSpace p S.h,
      (∀ σ ∈ K, P σ ∈ S.lat 0 ∧ S.be (P σ) = chiTwistedAction S σ x - x) ∧
      (∀ P' : N.H → padicRationalSpace p S.h, (∀ σ ∈ K, P' σ ∈ S.lat 0 ∧ S.be (P' σ) = chiTwistedAction S σ x - x) →
        ∀ σ ∈ K, P' σ = P σ) ∧
      ContinuousOn P (K : Set N.H) ∧
      (∀ σ ∈ K, ∀ τ ∈ K, P (σ * τ) = P σ + S.act (σ : G) (P τ)) ∧
      (∀ b ∈ S.lat 0, ∀ σ ∈ K,
        P σ + (S.act (σ : G) b - b) ∈ S.lat 0 ∧
        S.be (P σ + (S.act (σ : G) b - b)) = chiTwistedAction S σ (x + S.be b) - (x + S.be b))

def leafClassStabilizersOpen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S → S.sDom →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (N : leafBundle S L Y) (XX : Finset Cp) (mx : Cp → ℕ),
      (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) →
      (∀ x ∈ XX, 0 < mx x) → ∑ x ∈ XX, mx x = N.B.m →
      (∀ σ : N.H, ∀ x ∈ XX, ∃ x' ∈ XX, chiTwistedAction S σ x - x' ∈ leafClassLattice S) →
      ∀ x ∈ XX, leafClassStabilizerOpen N x

def leafBundleStructureTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L), AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ N : leafBundle S L Y,
      ∃ XX E mx, leafClassDecomposition N XX E mx ∧ leafEigensectionLiesInClass N XX E ∧ ∀ x ∈ XX, leafClassStabilizerOpen N x

end

end AbsoluteGrothendieck.SenOperatorRankOne.Stmt
