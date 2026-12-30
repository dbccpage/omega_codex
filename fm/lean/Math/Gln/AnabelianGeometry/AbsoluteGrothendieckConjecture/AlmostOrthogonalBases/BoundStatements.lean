import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Statement

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

section Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def coboundaryBound (S : W4Base p Cp G) (H : Subgroup G) (a : padicRationalSpace p S.h) (c : ℝ) : Prop :=
  ∀ g ∈ S.PolydiscTateAlgebra (S.fix H), ∀ k ∈ S.PolydiscTateAlgebra (S.fix H), k ≠ 0 → ∀ ε : ℝ,
    (∀ σ ∈ H, S.act σ a - a ∈ S.T →
      S.gauss (S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ a - a)) * k - g * S.semilinearActPowerSeries σ k) ≤
        ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k)) →
    S.gauss g ≤ (p : ℝ) ^ c * ε * S.gauss k

def tateBoundCyclotomicPow (S : W4Base p Cp G) : Prop :=
  ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ i : ℕ, 1 ≤ i → ∃ cT : ℝ,
    ∀ (ν : ℕ) (o : Cp), o ∈ S.C → ∀ ε : ℝ,
    (∀ σ : H, (∀ v j, ‖(((AbsoluteGrothendieck.PadicPeriodAnalysis.R.latticeRepresentation S).comp H.subtype) σ v - v) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
      ‖(S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖S.ι (S.chi σ : ℤ_[p]) ^ i * (σ : G) • o - o‖ ≤ ε) →
    ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

def almostOrthogonalUpTo (S : W4Base p Cp G) (n : ℕ) {m Q : ℕ} (U : Fin m → Fin m → S.PS)
    (e : Fin m → Fin Q → S.Ainf) (i : ℕ) (C : ℝ) : Prop :=
  (∀ j k : Fin m, k.val < i → U j k ∈ S.PolydiscTateAlgebra S.F') ∧ (∀ k : Fin m, k.val < i → U k k ≠ 0) ∧
  ∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∀ k : Fin m, k.val < i →
    S.snorm (la k) * vectorSpectralNorm S (triangularCombination S U e k) ≤
      C * vectorSpectralNorm S (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), la j • triangularCombination S U e j)

end Defs

def expLatticeStableSubgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G),
    (0 : padicRationalSpace p S.h) ∈ S.T ∧ (∀ a ∈ S.T, ∀ b ∈ S.T, a + b ∈ S.T) ∧ (∀ a ∈ S.T, -a ∈ S.T) ∧
    (∀ σ : G, ∀ a ∈ S.T, S.act σ a ∈ S.T) ∧ (∀ a ∈ S.T, (p : ℚ_[p]) • a ∈ S.T)

def finiteOrderModExpLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G),
    ∀ a : padicRationalSpace p S.h, ∃ ν : ℕ, (p : ℚ_[p]) ^ ν • a ∈ S.T

def finiteTorsionClassesMod : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ ν : ℕ, ∃ R0 : Finset (padicRationalSpace p S.h), ∀ a : padicRationalSpace p S.h, (p : ℚ_[p]) ^ ν • a ∈ S.T →
      ∃ r ∈ R0, a - r ∈ S.T

def coboundaryBoundShiftInvariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S →
    ∀ (H : Subgroup G) (a t : padicRationalSpace p S.h) (c : ℝ), t ∈ S.T → coboundaryBound S H a c →
      coboundaryBound S H (a + t) c

def coboundaryBoundSingle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S → 3 ≤ p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ (H : Subgroup G), IsOpen (H : Set G) →
    ∀ a : padicRationalSpace p S.h, a ∉ S.T → ∃ c : ℝ, coboundaryBound S H a c

def tateBoundPowOfBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), 3 ≤ p → admissibleBase S →
    tateBoundCyclotomicPow S

def almostOrthogonalInductionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), admissibleBase S → 3 ≤ p →
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → gaussFieldComponentBound S → ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ (m : ℕ) (Ci : ℝ),
    ∃ Ci' : ℝ, 0 < Ci' ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
    ∀ (Q : ℕ) (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (e : Fin m → Fin Q → S.Ainf),
      (∀ σ ∈ H, ∀ i j, Ut σ i j ∈ S.A n S.F') →
      (∀ σ ∈ H, ∀ v : Fin Q → S.Ainf, (∀ i, v i ∈ S.A n S.F') →
        vectorSpectralNorm S ((Ut σ).mulVec (entrywiseAction S σ v)) = vectorSpectralNorm S v) →
      (∀ k i, e k i ∈ S.A n S.F') →
      (∀ la : Fin m → S.Ainf, (∀ k, la k ∈ S.A n S.F') → ∑ k, la k • e k = 0 → la = 0) →
      (∀ σ ∈ H, ∀ k, (Ut σ).mulVec (entrywiseAction S σ (e k)) = e k) →
      ∀ (i : ℕ), i < m → ∀ U : Fin m → Fin m → S.PS, almostOrthogonalUpTo S n U e i Ci →
        ∃ U' : Fin m → Fin m → S.PS, (∀ j k : Fin m, k.val < i → U' j k = U j k) ∧
          almostOrthogonalUpTo S n U' e (i + 1) Ci'

end

end AbsoluteGrothendieck.UniformSenBounds.Core
