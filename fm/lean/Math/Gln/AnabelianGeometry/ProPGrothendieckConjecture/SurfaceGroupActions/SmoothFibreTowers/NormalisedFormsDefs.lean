import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
def NormalisedFormsLimit : Prop := ForAllBaseCharts fun p _ _ Y Z W _ _ _ h r x _ c => ∀ X t₀ (S : W.X.ValuationRings → NodalCurveWithGroup p Y.Q Y.g) (F : W.X.ValuationRings → MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]) (D : Set W.X.ValuationRings), D ⊆ c.Y0 →
  (∀ V ∈ D, Z.IsBoundedFibreOverLine (W.De V) X t₀ (S V) ∧ IsPulledBackChowForm (S V) r x (F V)) →
  A.Lim D (A.Rb (io p) D) fun _ _ ξ ξ' => ∀ e e', ξ (fun V => (F V).coeff e) * ξ' (fun V => (F V).coeff e') = ξ (fun V => (F V).coeff e') * ξ' (fun V => (F V).coeff e)
def NormalisedFormsMoved : Prop := ForAllBaseCharts fun p _ _ _ Z W _ _ _ _ r x _ _ => ∀ X t₀, ∀ V ∈ W.P, ∀ e S S' F F', Z.pr e = 1 → (∀ q, r (Z.κ e q) = r q) → Z.IsBoundedFibreOverLine (W.De V) X t₀ S → Z.IsBoundedFibreOverLine (W.De (W.π e • V)) X t₀ S' →
  IsPulledBackChowForm S r x F → IsPulledBackChowForm S' r x F' → ∃ a : ℂ_[p], ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 m →
    NodalCurveReduction.e2 F' (fun j => l (Z.κ e⁻¹ (x j))) (fun j => m (Z.κ e⁻¹ (x j))) = a * NodalCurveReduction.e2 F (l ∘ x) (m ∘ x)
def OpenGroupOverLine : Prop := ForAllBaseCharts fun p _ _ _ Z W _ _ _ _ r _ t _ => ∀ (U : OpenSubgroup Z.E) (T : Set W.X.Ω), T.Finite → ∃ H : OpenSubgroup (W.X.Ω ≃ₐ[(Qb p)⟮t⟯] W.X.Ω), ∀ s ∈ H, ∃ e ∈ U,
  (∀ z, W.π e z = s z) ∧ W.π e ∈ W.X.PointwiseFixingSubgroup (T ∪ W.X.ConstantField₃) ∧ Z.pr e = 1 ∧ (∀ q, r (Z.κ e q) = r q) ∧ (∀ V : W.X.ValuationRings, s • V = W.π e • V) ∧
    ∀ B R V, V ∈ A.PlacesOffFiniteSet (io p) t B ∩ A.vl (io p) t ⁻¹' R → s • V ∈ A.PlacesOffFiniteSet (io p) t B ∩ A.vl (io p) t ⁻¹' R
def EquivariantHomsExtendToCocycles : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) (N : OpenNormalSubgroup Y.Q) (ψ l : Y.Q → ℂ_[p]), N.toSubgroup ≤ O.toSubgroup → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ 0 → (∀ u ∈ N, ψ u = 1) →
  NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → (∀ o ∈ O, ∀ u ∈ N, l (o * u * o⁻¹) = ψ o * l u) → ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ Set.EqOn c l N
def WeightZeroCocyclesOnOneSubgroup : Prop := SurfaceActionWeightCriterion.AA fun p _ Y Z A => ∀ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (O : Subgroup Y.Q) (N : OpenSubgroup Y.Q) h (x : Ix h → Y.Q) ζ ψ, Y.IsSurfaceSystemOf O x → Z.HasWeightsZeroOne₂ A → N.toSubgroup ≤ O → NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 →
  ψ ∘ x = algebraMap SeriesGrowthTranscendence.Ab _ ∘ ζ → (∀ u ∈ N, ψ u = 1) → ∀ w, w ∈ Z.W0 A O x ζ ↔ ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ c ∈ Z.WeightHomSpan₂ A N 0
def NormalisedPullbacksExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (h n : ℕ) (F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)) (A : Matrix (Fin h) (Ix h) ℂ_[p]), NodalCurveReduction.IsSymmetricBihomogeneous n F → Function.Surjective A.mulVec →
  F.IsHomogeneous (2 * n) ∧ (∃ F', IsNormalisedPullback F A F') ∧ ∀ F', IsNormalisedPullback F A F' → F'.IsHomogeneous (2 * n) ∧ ∃ c ≠ 0, ∀ a b, NodalCurveReduction.e2 F' a b = c * NodalCurveReduction.e2 (map (algebraMap _ ℂ_[p]) F) (A *ᵥ a) (A *ᵥ b)
end ProPGrothendieck.SurfaceActionLimitTower.J
