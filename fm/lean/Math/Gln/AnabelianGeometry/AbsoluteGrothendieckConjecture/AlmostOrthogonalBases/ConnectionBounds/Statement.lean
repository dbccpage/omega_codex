import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

def derivationShiftLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
    ∀ (γ : Cp) (δ : ℝ), 0 < δ → (∀ b ∈ S.lat 0, δ ≤ ‖γ - S.be b‖) →
    ∃ c : ℝ, 0 < c ∧ ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ f ∈ S.A n ⊤,
      c * S.snorm f ≤ S.snorm (Y.dA n f + S.mono 0 (MvPowerSeries.C γ) * f)


def normLeFirstCoordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∃ K : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
      vectorSpectralNorm S v ≤ K * vectorSpectralNorm S (firstCoordinates eqv v)

def projectorsUniformlyBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∀ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
      (mx : Cp → ℕ), AbsoluteGrothendieck.SenOperatorRankOne.Stmt.leafClassDecomposition N XX E mx → ∀ C0 : ℝ, LeafDerivationBound S L Y C0 →
    ∃ Cq : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ x ∈ XX,
      ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
        vectorSpectralNorm S (((E x (Y.rho n)).map (Y.jt n)).mulVec v) ≤ Cq * vectorSpectralNorm S v


section ConnectionOnLeafBundle

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def isExtendedConnection (N : leafBundle S L Y) (n : ℕ)
    (naA : (Fin N.B.n → S.Ainf) →+ (Fin N.B.n → S.Ainf)) : Prop :=
  (∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA v ∈ subbundleTowerSections N n (N.B.e (Y.rho n))) ∧
  (∀ c ∈ S.A n ⊤, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA (c • v) = Y.dA n c • v + c • naA v) ∧
  (∀ w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n),
    naA (fun i => Y.jt n (w i)) = fun i => Y.jt n (N.B.na w i))

end ConnectionOnLeafBundle

def connectionUniformlyBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∀ C0 : ℝ, LeafDerivationBound S L Y C0 →
    ∃ la : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ naA, isExtendedConnection N n naA →
      ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), vectorSpectralNorm S (naA v) ≤ la * vectorSpectralNorm S v

def eigenvectorGeneration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (N : leafBundle S L Y)
      (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
      (mx : Cp → ℕ), AbsoluteGrothendieck.SenOperatorRankOne.Stmt.leafClassDecomposition N XX E mx →
    ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ naA, isExtendedConnection N n naA →
      (∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
        (∀ x ∈ XX, ((E x (Y.rho n)).map (Y.jt n)).mulVec v ∈ subbundleTowerSections N n (E x (Y.rho n))) ∧
        v = ∑ x ∈ XX, ((E x (Y.rho n)).map (Y.jt n)).mulVec v) ∧
      ∀ x ∈ XX, (∀ u ∈ subbundleTowerSections N n (E x (Y.rho n)),
          u ∈ subbundleTowerSections N n (N.B.e (Y.rho n)) ∧ naA u ∈ subbundleTowerSections N n (E x (Y.rho n))) ∧
        ∃ (k : ℕ) (ws : Fin k → Fin N.B.n → S.Ainf),
          (∀ j, ws j ∈ subbundleTowerSections N n (E x (Y.rho n)) ∧
            naA (ws j) = S.mono 0 (MvPowerSeries.C x) • ws j) ∧
          ∀ u ∈ subbundleTowerSections N n (E x (Y.rho n)), ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
            u = ∑ j, g j • ws j


def almostOrthogonalEigenfamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∀ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
      (mx : Cp → ℕ), AbsoluteGrothendieck.SenOperatorRankOne.Stmt.leafClassDecomposition N XX E mx → ∀ C0 : ℝ, LeafDerivationBound S L Y C0 →
    ∃ K : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ naA, isExtendedConnection N n naA →
      ∃ (k : ℕ) (b : Fin k → Fin N.B.n → S.Ainf) (cls : Fin k → Cp),
        (∀ j, cls j ∈ XX ∧ b j ∈ subbundleTowerSections N n (E (cls j) (Y.rho n))) ∧
        (∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), ∃ d ∈ S.A n ⊤, d ≠ 0 ∧
          ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧ d • v = ∑ j, g j • b j) ∧
        ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ j,
          S.snorm (g j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, g i • b i)

def triangularLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (K c : ℝ), 0 < c → ∀ k : ℕ, ∃ c' : ℝ, 0 < c' ∧
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q : ℕ) (Φ : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (b : Fin k → Fin q → S.Ainf)
      (cc : Fin k → Fin k → S.Ainf) (d : Fin k → S.Ainf) (γ0 γ : Cp),
      (∀ j i, b j i ∈ S.A n ⊤) → (∀ j i, cc j i ∈ S.A n ⊤) →
      (∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ j,
        S.snorm (g j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, g i • b i)) →
      (∀ f ∈ S.A n ⊤, ∀ j, Φ (f • b j) = Y.dA n f • b j + f • Φ (b j)) →
      (∀ j i, Φ (b j) i ∈ S.A n ⊤) →
      (∀ j, d j ∈ S.A n ⊤ ∧ d j ≠ 0) →
      (∀ j, d j • (Φ (b j) - S.mono 0 (MvPowerSeries.C γ0) • b j) =
        ∑ i ∈ Finset.univ.filter (fun i => i < j), cc j i • b i) →
      (∀ j i, i < j →
        S.snorm (cc j i) * vectorSpectralNorm S (b i) ≤ K * (S.snorm (d j) * vectorSpectralNorm S (b j))) →
      (∀ f ∈ S.A n ⊤, c * S.snorm f ≤
        S.snorm (Y.dA n f + S.mono 0 (MvPowerSeries.C (γ0 - γ)) * f)) →
      ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) →
        c' * vectorSpectralNorm S (∑ j, g j • b j) ≤
          vectorSpectralNorm S (Φ (∑ j, g j • b j) - S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j)


def quotientDerivationLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
    ∀ (γ : Cp) (δ : ℝ), 0 < δ → (∀ b ∈ S.lat 0, δ ≤ ‖γ - S.be b‖) →
    ∃ c : ℝ, 0 < c ∧ ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ F ∈ S.A n ⊤, ∀ d ∈ S.A n ⊤, d ≠ 0 →
      c * (S.snorm F * S.snorm d) ≤
        S.snorm (Y.dA n F * d - F * Y.dA n d + S.mono 0 (MvPowerSeries.C γ) * (F * d))

def positiveDistanceFromLatticeImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G),
    ∀ z : Cp, (∀ b ∈ S.lat 0, z ≠ S.be b) → ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ S.lat 0, δ ≤ ‖z - S.be b‖

def triangularLowerBoundQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (K c : ℝ), 0 < c → ∀ k : ℕ, ∃ c' : ℝ, 0 < c' ∧
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q : ℕ) (Φ : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (b : Fin k → Fin q → S.Ainf)
      (cc : Fin k → Fin k → S.Ainf) (d e : Fin k → S.Ainf) (γ0 γ : Cp),
      (∀ j i, b j i ∈ S.A n ⊤) → (∀ j i, cc j i ∈ S.A n ⊤) →
      (∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ j,
        S.snorm (g j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, g i • b i)) →
      (∀ f ∈ S.A n ⊤, ∀ j, Φ (f • b j) = Y.dA n f • b j + f • Φ (b j)) →
      (∀ j i, Φ (b j) i ∈ S.A n ⊤) →
      (∀ j, d j ∈ S.A n ⊤ ∧ d j ≠ 0 ∧ e j ∈ S.A n ⊤ ∧ e j ≠ 0) →
      (∀ j, e j • (d j • Φ (b j) - Y.dA n (d j) • b j -
          S.mono 0 (MvPowerSeries.C γ0) • (d j • b j)) =
        ∑ i ∈ Finset.univ.filter (fun i => i < j), cc j i • b i) →
      (∀ j i, i < j → S.snorm (cc j i) * vectorSpectralNorm S (b i) ≤
        K * (S.snorm (e j) * S.snorm (d j) * vectorSpectralNorm S (b j))) →
      (∀ F ∈ S.A n ⊤, ∀ w ∈ S.A n ⊤, w ≠ 0 → c * (S.snorm F * S.snorm w) ≤
        S.snorm (Y.dA n F * w - F * Y.dA n w + S.mono 0 (MvPowerSeries.C (γ0 - γ)) * (F * w))) →
      ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ δ ∈ S.A n ⊤, δ ≠ 0 →
        c' * (vectorSpectralNorm S (∑ j, g j • b j) * S.snorm δ) ≤
          vectorSpectralNorm S (δ • (Φ (∑ j, g j • b j) - S.mono 0 (MvPowerSeries.C γ) • ∑ j, g j • b j) -
            Y.dA n δ • ∑ j, g j • b j)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
