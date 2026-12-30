import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Matrix Filter Topology
def IsOpenHomologyQuotient {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (D R : Subgroup E) (n : ℕ) (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := (Continuous μ ∧ ∃ (P : OpenNormalSubgroup E) (f : E → Fin n → ℚ_[p]), ContinuousOn f ↑(D ⊓ P.toSubgroup) ∧
  Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)) = ⊤ ∧ ∀ d ∈ D ⊓ P.toSubgroup, (∀ d' ∈ D ⊓ P.toSubgroup, f (d * d') = f d + f d') ∧ (∀ e, f (e * d * e⁻¹) = μ e *ᵥ f d) ∧ (d ∈ R → f d = 0)) ∧ ∀ e, Tendsto (fun k : ℕ => μ e ^ p ^ k) atTop (𝓝 1)
def QuotientUnramifiedProP : Prop := S.ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ R : Subgroup E, R.Normal → IsClosed (R : Set E) → (∀ d ∈ D, (S.IsInertiaAtClosedPoint A (ϖ d) → d ∈ R) ∧ ∀ U : OpenNormalSubgroup E, R ≤ U → ∃ k, d ^ p ^ k ∈ U) → PositiveAndGeneralWeights p (IsOpenHomologyQuotient D R)
def RamifiedDeterminantPlace : Prop := S.ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup E) e, (∀ i, S.IsCoverHomologyQuotient A ϖ D (μ i) ∧ (∀ e, Tendsto (fun k : ℕ => μ i e ^ p ^ k) atTop (𝓝 1)) ∧
  ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → ¬ IsOfFinOrder (μ 0 e).det → ∃ (s : E) (φ : ℂ_[p] →+ ℂ_[p]), (∀ i, ∀ z ∈ rt (μ i s), φ z = 0 ∨ φ z = 1) ∧ ∃ z ∈ rt (μ 0 s), φ z = 1
def HomologyQuotientImplications : Prop := (IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure → IR.SingleIrreducibleLayer.RamifiedPlaceExists → S.HodgeTateWeightsZeroOne₂ → G.SPf → RamifiedDeterminantPlace) ∧ (IR.SingleIrreducibleLayer.WeightedBaseCurveCase → RamifiedDeterminantPlace → QuotientUnramifiedProP) ∧ (QuotientUnramifiedProP → GeometricGroupStatement (· = 1))
end ProPGrothendieck.SO.A.U
