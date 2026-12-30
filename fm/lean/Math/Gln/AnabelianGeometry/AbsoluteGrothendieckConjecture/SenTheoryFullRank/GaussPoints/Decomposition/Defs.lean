import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def ComponentDecompositionBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F → S.finOverF' F →
    ∃ CF : ℝ, ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (f a) ≤ CF * S.snorm (∑ b ∈ s, S.mono b (f b))

def FixedGaussFieldBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (H : Subgroup G), IsOpen (H : Set G) →
    ∃ ν0 : ℕ, ∃ cR : ℝ, ∀ (a : padicRationalSpace p S.h) (ν : ℕ), ν0 ≤ ν →
    (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T →
    ∀ g ∈ S.PolydiscTateAlgebra (S.fix H), ∀ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, S.act σ a - a ∈ S.T →
        S.gauss (S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ a - a)) * k - g * S.semilinearActPowerSeries σ k) ≤
          ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k)) →
      S.gauss g ≤ (p : ℝ) ^ cR * ε * S.gauss k

def AxLemmaDescent {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∀ n : ℕ, D.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm x ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
    (∀ σ ∈ H, S.snorm (D.actA σ x - x) ≤ δ) → ∀ η : ℝ, 0 < η →
    ∃ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 ∧ ∃ u ∈ S.A n (S.fix H),
      S.snorm (S.mono 0 k * x - u) ≤ S.gauss k * max ((p : ℝ) ^ 2 * δ) η

def DescendedComponentsBound {S : W4Base p Cp G} (D : LeafData S) : Prop :=
  W4Norm S → ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ m2 : ℕ, D.n0 ≤ m2 ∧ ∃ CF : ℝ, ∃ b0 : ℝ, ∀ b : ℝ, b0 ≤ b →
    ∀ n : ℕ, m2 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm x ≤ 1 →
    (∀ σ ∈ H, S.snorm (D.actA σ x - x) ≤ (p : ℝ) ^ (-b)) →
    ∃ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 ∧ ∃ u3 ∈ S.A m2 ⊤,
      S.snorm (S.mono 0 k * x - u3) ≤ (p : ℝ) ^ (-2 : ℝ) * S.gauss k ∧
      S.snorm u3 ≤ CF * S.gauss k

def TorsionCharacterNearOne (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∃ m' : ℕ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → ∀ n : ℕ, m' ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ y : Fin S.h → Cp, (∀ i, y i ∈ C1) →
      (∀ i, ‖y i - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - m'))) →
      ∃ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
        (∀ j, δ j ∈ C1) ∧ (∀ l, δ' l ∈ C1) ∧
        (∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) ∧ (∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖) ∧
        ∃ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) ∧
          (∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) ∧
          ∀ m : Fin S.h → ℤ, Y (scaledLatticeVector S n m) = ∏ i, y i ^ m i

def DecompositionFiniteExtension (S : W4Base p Cp G) : Prop :=
  W4Norm S → KummerSupNormMultiplicative S → ∀ F0 F : Subfield Cp, IsClosed (F0 : Set Cp) →
    S.C ≤ F0 → (∀ j, S.ta j ∈ F0) →
    IsClosed (F : Set Cp) → S.F' ≤ F → F0 ≤ F → isFinitelySpannedOver F0 F → ∀ K : ℝ,
    componentBoundOver S F0 K → ∃ K' : ℝ, componentBoundOver S F K'


def TorsionCharacterNearOneRadius (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ ρ : ℝ, 0 < ρ → ∃ m' : ℕ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → ∀ n : ℕ, m' ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ y : Fin S.h → Cp, (∀ i, y i ∈ C1) →
      (∀ i, ‖y i - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - m'))) →
      ∃ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
        (∀ j, δ j ∈ C1) ∧ (∀ l, δ' l ∈ C1) ∧ (∀ j, ‖δ j‖ ≤ ρ) ∧ (∀ l, ‖δ' l‖ ≤ ρ) ∧
        ∃ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) ∧
          (∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) ∧
          ∀ m : Fin S.h → ℤ, Y (scaledLatticeVector S n m) = ∏ i, y i ^ m i

def GroupRingComponentBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∃ K : ℝ, ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp),
      (∀ v ∈ s, v ∈ S.lat n) → (∀ v ∈ s, a v ∈ closedGaussVariableField S) →
      ∀ b ∈ s, S.gauss (expSumComponentAt S s a b) ≤
        K * S.snorm (∑ v ∈ s, S.mono v (MvPowerSeries.C (a v)))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A
