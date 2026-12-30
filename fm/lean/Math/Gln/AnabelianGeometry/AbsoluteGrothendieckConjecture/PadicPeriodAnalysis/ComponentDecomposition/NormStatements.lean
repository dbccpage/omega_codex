import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def normedFieldExpSeries {L : Type*} [NormedField L] (y : L) : L := ∑' n : ℕ, y ^ n / (n.factorial : L)

def lieCoordPairing (S : W4Base p Cp G) (t : padicRationalSpace p S.h) (δ : Fin (S.d + 1) → Cp)
    (δ' : Fin S.e → Cp) : Cp :=
  ∑ j, S.c j t * δ j + ∑ l, S.up l t * δ' l

def spectralNormBasicProps (S : W4Base p Cp G) : Prop :=
  W4Norm S →
    (∀ x, 0 ≤ S.snorm x) ∧
    (∀ n, ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y)) ∧
    (∀ n, ∀ x ∈ S.A n ⊤, ∀ c : Cp,
      S.snorm (S.mono 0 (MvPowerSeries.C c) * x) = ‖c‖ * S.snorm x) ∧
    (∀ (b : padicRationalSpace p S.h) (f : S.PS), f ∈ S.PolydiscTateAlgebra ⊤ → S.snorm (S.mono b f) = S.gauss f)

def TaMonomialOverSubfield (S : W4Base p Cp G) (C1 : Subfield Cp) : Prop :=
  ∀ P : MvPolynomial (Fin S.d) Cp, (∀ I, P.coeff I ∈ C1) →
    ‖MvPolynomial.eval (fun i => S.ta i.succ) P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i)

def smallTranslationIsometry (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 → C1 ≤ S.F' →
  TaMonomialOverSubfield S C1 →
  ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
  ∀ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
    (∀ j, δ j ∈ C1) → (∀ l, δ' l ∈ C1) →
    (∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) → (∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖) →
    ∀ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) →
      (∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) →
      ∀ (s : Finset (padicRationalSpace p S.h)) (cf : padicRationalSpace p S.h → Cp), (∀ b ∈ s, b ∈ S.lat n) →
        (∀ b ∈ s, cf b ∈ C1) →
        S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b))) =
          S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b)))

def fixedLevelComponentBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ m' : ℕ, ∃ K : ℝ, ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (a : padicRationalSpace p S.h),
    (∀ b ∈ s, b - a ∈ S.lat m') →
    (∀ b ∈ s, ∀ b' ∈ s, b - b' ∈ AddSubgroup.closure S.T → b = b') →
    (∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) →
    ∀ b ∈ s, S.gauss (f b) ≤ K * S.snorm (∑ b' ∈ s, S.mono b' (f b'))

def scaledLatticeVector (S : W4Base p Cp G) (n : ℕ) (m : Fin S.h → ℤ) : padicRationalSpace p S.h :=
  fun i => (p : ℚ_[p]) ^ (-(n : ℤ)) * (m i : ℚ_[p])

def charactersNearOneAreExp (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∃ m' : ℕ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → ∀ n : ℕ, m' ≤ n → S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ y : Fin S.h → Cp, (∀ i, y i ∈ C1) →
      (∀ i, ‖y i - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - m'))) →
      ∃ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
        (∀ j, δ j ∈ C1) ∧ (∀ l, δ' l ∈ C1) ∧
        (∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) ∧ (∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖) ∧
        ∃ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) ∧
          (∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) ∧
          ∀ m : Fin S.h → ℤ, Y (scaledLatticeVector S n m) = ∏ i, y i ^ m i

def componentBoundIntExponents (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∃ K : ℝ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → TaMonomialOverSubfield S C1 → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (Fin S.h → ℤ)) (cf : (Fin S.h → ℤ) → Cp), (∀ m ∈ s, cf m ∈ C1) →
      (∀ m ∈ s, ∀ m' ∈ s, scaledLatticeVector S n m - scaledLatticeVector S n m' ∈ AddSubgroup.closure S.T →
        m = m') →
      ∀ m ∈ s, ‖cf m‖ ≤ K * S.snorm (∑ m' ∈ s, S.mono (scaledLatticeVector S n m') (MvPowerSeries.C (cf m')))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
