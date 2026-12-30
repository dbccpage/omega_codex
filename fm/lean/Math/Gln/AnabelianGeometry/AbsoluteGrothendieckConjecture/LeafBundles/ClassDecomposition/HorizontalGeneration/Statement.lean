import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.StableIdeals

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def nakayamaWithNorm (S : W4Base p Cp G) (L : LeafData S) : Prop :=
  W4Norm S → ∀ n, L.n0 ≤ n → ∀ JA : Set S.Ainf, JA ⊆ S.A n ⊤ →
    (∀ a ∈ JA, ∀ b ∈ JA, a + b ∈ JA) → (∀ x ∈ S.A n ⊤, ∀ b ∈ JA, x * b ∈ JA) →
    (∃ g ∈ S.A n ⊤, 1 + S.mono 0 (MvPowerSeries.X 0) * g ∈ JA) →
    ∃ h ∈ S.PolydiscTateAlgebra ⊤, S.mono 0 (1 + MvPowerSeries.X 0 * h) ∈ JA

def taylorDerivStableIdealContainsOne (S : W4Base p Cp G) : Prop :=
  ∀ J0 : Set S.PS, J0 ⊆ S.PolydiscTateAlgebra ⊤ →
    (∀ a ∈ J0, ∀ b ∈ J0, a + b ∈ J0) → (∀ f ∈ S.PolydiscTateAlgebra ⊤, ∀ b ∈ J0, f * b ∈ J0) →
    (∀ b ∈ J0, MvPowerSeries.pderiv (R := Cp) 0 b ∈ J0) →
    (∃ h ∈ S.PolydiscTateAlgebra ⊤, 1 + MvPowerSeries.X 0 * h ∈ J0) → (1 : S.PS) ∈ J0

def stableLevelIdealEqTop {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ JA : Set S.Ainf, JA ⊆ S.A n ⊤ →
    (∀ a ∈ JA, ∀ b ∈ JA, a + b ∈ JA) → (∀ x ∈ S.A n ⊤, ∀ b ∈ JA, x * b ∈ JA) →
    (∀ b ∈ JA, Y.dA n b ∈ JA) →
    (∃ g ∈ S.A n ⊤, 1 + S.mono 0 (MvPowerSeries.X 0) * g ∈ JA) → (1 : S.Ainf) ∈ JA

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
