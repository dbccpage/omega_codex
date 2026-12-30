import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def openSubgroupLatticeActionStatement (S : W4Base p Cp G) : Prop :=
  ∀ (H : Subgroup G), IsOpen (H : Set G) →
  ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))),
    (∀ v, Continuous fun σ : H => ρ σ v) →
    (∀ σ : H, (σ : G) ∈ S.De → ρ σ = 1) →
    ∃ cT : ℝ, ∀ (ν : ℕ) (o : Cp), o ∈ S.C → ∀ ε : ℝ,
      (∀ σ : H, (∀ v i, ‖(ρ σ v - v) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
        ‖(S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖S.ι (S.chi σ : ℤ_[p]) * (σ : G) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

def kummerExtensionStructure (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F →
    ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ x ∈ S.A n F, x ≠ 0 → ∃ y ∈ S.A n F, ∃ f ∈ S.PolydiscTateAlgebra F, f ≠ 0 ∧ x * y = S.mono 0 f

def gaussFieldComponentBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∀ F : Subfield Cp, IsClosed (F : Set Cp) → S.F' ≤ F → S.finOverF' F →
    ∃ CF : ℝ, ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
      ∀ a ∈ s, S.gauss (f a) ≤ CF * S.snorm (∑ b ∈ s, S.mono b (f b))

def gaussFieldCharacterEstimate (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∀ (H : Subgroup G), IsOpen (H : Set G) →
    ∃ ν0 : ℕ, ∃ cR : ℝ, ∀ (a : padicRationalSpace p S.h) (ν : ℕ), ν0 ≤ ν →
    (p : ℚ_[p]) ^ ν • a ∈ S.T → (p : ℚ_[p]) ^ (ν - 1) • a ∉ S.T →
    ∀ g ∈ S.PolydiscTateAlgebra (S.fix H), ∀ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, S.act σ a - a ∈ S.T →
        S.gauss (S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ a - a)) * k - g * S.semilinearActPowerSeries σ k) ≤
          ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k)) →
      S.gauss g ≤ (p : ℝ) ^ cR * ε * S.gauss k

def almostInvariantApproximation {S : W4Base p Cp G} (D : LeafData S) (H : Subgroup G) : Prop :=
  ∀ ε : ℝ, ε < 1 → ∃ ε' : ℝ, ε' < 1 ∧
    ∀ (κ : Cp), κ ≠ 0 → ‖κ‖ ≤ 1 → ∀ (f : S.integralPowerSeries),
      (∃ g : S.integralPowerSeries, (f : MvPowerSeries (Fin S.g) Cp) = C κ * (g : MvPowerSeries (Fin S.g) Cp)) →
      (∀ σ ∈ H, ∀ (I : Fin S.g →₀ ℕ),
        ‖coeff I ((D.actR σ f : MvPowerSeries (Fin S.g) Cp) - (f : MvPowerSeries (Fin S.g) Cp))‖ ≤ ε * ‖κ‖) →
      ∀ I : Fin S.g →₀ ℕ, I ≠ 0 → ‖coeff I (f : MvPowerSeries (Fin S.g) Cp)‖ ≤ ε' * ‖κ‖

def almostInvariantTheoremMonomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.taAreMonomialVariables) (D : LeafData S),
    openSubgroupLatticeActionStatement S → ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt
