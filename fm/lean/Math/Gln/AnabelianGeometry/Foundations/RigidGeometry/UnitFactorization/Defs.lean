import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.IntegralSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.UnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
def RationalSeriesSubring₃ (S : Sv P r) : Subring S.K := CoeffSubringSeries S.C k.1.toSubring (isClosed_finiteExtension_padicComplex k)
theorem isClosed_rationalSeriesSubring₂ (S : Sv P r) : IsClosed (RationalSeriesSubring₃ S : Set S.K) := isClosed_coeffSubringSeries S.C _ _
def RationalPart (S : Sv P r) (U : Subring S.K) : Subring S.K := U ⊓ RationalSeriesSubring₃ S
theorem isClosed_rationalPart (S : Sv P r) (U : Subring S.K) (hU : IsClosed (U : Set S.K)) : IsClosed (RationalPart S U : Set S.K) :=
  hU.inter (isClosed_rationalSeriesSubring₂ S)
theorem isClosed_rationalPart_A (S : Sv P r) : IsClosed (RationalPart S S.C.A : Set S.K) := isClosed_rationalPart S _ (isClosed_subring_A₂ S.C.toCe)
theorem isClosed_rationalPart_B (S : Sv P r) : IsClosed (RationalPart S S.C.B : Set S.K) := isClosed_rationalPart S _ S.C.um.2.2.2
end D
def RationalUnitInverses : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    (S : Sv P r) (S' : Sv P r') (W : DoubleSeries S S') (β : W.K), β ∈ W.C.B → Un W.C.B β → ‖β‖ ≤ 1 → β ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) →
  ∃ β' ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S), β * β' = 1
def LogProductPowerNormalUnitForm : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    (S : Sv P r) (S' : Sv P r') (W : DoubleSeries S S') (n : ℕ) (w : Fin n → W.K),
  (∀ i, ‖w i - 1‖ ≤ ρ ∧ ∀ j m, S.CoverSeriesCondition (W.C.co (w i) j m)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) →
  ∃ (N : ℕ) (v₁ u₁ v₂ u₂ x x' y y' : W.K), 0 < N ∧ (∏ i, w i) ^ N * v₂ = v₁ * x * y ∧
    v₁ * u₁ = 1 ∧ v₂ * u₂ = 1 ∧ x * x' = 1 ∧ y * y' = 1 ∧
    W.C.h (v₁ - 1) = v₁ - 1 ∧ W.C.h (v₂ - 1) = v₂ - 1 ∧ ‖v₁ - 1‖ ≤ ρ ∧ ‖v₂ - 1‖ ≤ ρ ∧ ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧
    v₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) ∧ u₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) ∧
    v₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) ∧ u₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) ∧
    x ∈ W.C.A ∧ x' ∈ W.C.A ∧ x ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) ∧ x' ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) ∧
    y ∈ W.C.B ∧ y' ∈ W.C.B
end PadicSections.G.LocalCurveModels.Q
