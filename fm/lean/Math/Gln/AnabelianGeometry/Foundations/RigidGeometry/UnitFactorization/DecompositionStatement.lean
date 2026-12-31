import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def PolarSeriesDecomposition : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    (S : Sv P r) (S' : Sv P r') (W : DoubleSeries S S') (Z : W.K), Z ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) → W.C.h Z = Z →
  (∀ j m, S.C.h (W.C.co Z j m) = 0) → ∃ Z₁ Z₂ : W.K, Z₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) ∧
    Z₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) ∧ W.C.h Z₁ = Z₁ ∧ W.C.h Z₂ = Z₂ ∧ Z = Z₁ + Z₂ ∧ ‖Z₁‖ ≤ ‖Z‖ ∧ ‖Z₂‖ ≤ ‖Z‖
def NormalFormsFromLogarithms : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    (S : Sv P r) (S' : Sv P r') (W : DoubleSeries S S') (n : ℕ) (w : Fin n → W.K) (Z₁ Z₂ : W.K),
  (∀ i, ‖w i - 1‖ ≤ ρ ∧ w i ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S)) →
  Z₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) → Z₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) →
  W.C.h Z₁ = Z₁ → W.C.h Z₂ = Z₂ → ∑ i, W.C.h (lo l (w i)) = Z₁ + Z₂ →
  ∃ (N : ℕ) (v₁ u₁ v₂ u₂ x x' y y' : W.K), 0 < N ∧ (∏ i, w i) ^ N * v₂ = v₁ * x * y ∧
    v₁ * u₁ = 1 ∧ v₂ * u₂ = 1 ∧ x * x' = 1 ∧ y * y' = 1 ∧
    W.C.h (v₁ - 1) = v₁ - 1 ∧ W.C.h (v₂ - 1) = v₂ - 1 ∧ ‖v₁ - 1‖ ≤ ρ ∧ ‖v₂ - 1‖ ≤ ρ ∧ ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧
    v₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) ∧ u₁ ∈ CoeffSubringSeries W.C (RationalPart S S.C.A) (isClosed_rationalPart_A S) ∧
    v₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) ∧ u₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) ∧
    x ∈ W.C.A ∧ x' ∈ W.C.A ∧ x ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) ∧ x' ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) ∧
    y ∈ W.C.B ∧ y' ∈ W.C.B
end PadicSections.G.LocalCurveModels.Q
