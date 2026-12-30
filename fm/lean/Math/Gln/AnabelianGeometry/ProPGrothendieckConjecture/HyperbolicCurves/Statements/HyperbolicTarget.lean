import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SurfaceActionLimitTower
def ForAllMapsToHyperbolicTarget (T : ℕ → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M M' : IntermediateField (PadicAlgCl p) Ω) C C' (h : Ge M →* P) (h' : Ge M' →* Q) (φ : P →* Q), p ≠ 2 → IsProPCurveGroup p C h → IsProPCurveGroup p C' h' → Continuous φ →
    (∃ x y : Q, x * y ≠ y * x) → T p (∀ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V → ∃ x, ∀ t : Ge M', (∀ y ∈ V, V.valuation (t.1 y - y) < 1) → h' t ≠ φ x) (∀ O : OpenSubgroup Q, ∀ ψ ∈ HodgeTateWeightZeroPart p h' O.toSubgroup, pl p φ O.toSubgroup ψ ∈ HodgeTateWeightZeroPart p h _)
      (∃ (O : OpenSubgroup Q) (ψ : O.toSubgroup → ℂ_[p]), Continuous ψ ∧ (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ pl p φ O.toSubgroup ψ ∉ HodgeTateWeightZeroPart p h _)
      (∃! f : M' →ₐ[PadicAlgCl p] M, ∃ θ : Ω ≃ₐ[PadicAlgCl p] Ω, (∀ z : M', θ z = f z) ∧ ∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (h u) = h' u')
def GeometricMapCriterion : Prop := ForAllMapsToHyperbolicTarget fun _ n k z g => n ∧ k ∧ z ↔ g
def ForAllTowerPoints (T : ℕ → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C
    (V W : ValuationSubring Ω) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)), p ≠ 2 → IsGaloisOverSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W →
    (∀ s ∈ U, (∀ x, s x ∈ V ↔ x ∈ V) → ∃ n ∈ NuS L C {p}, ∀ x, n.1 (s x) ∈ W ↔ x ∈ W) → T p (HasInfiniteOuterImage₂ {p} L C) (∃ n ∈ NuS L C {p}, ∀ x, n.1 x ∈ W ↔ x ∈ V)
def PointDeterminedByDecomposition : Prop := ForAllTowerPoints fun _ i g => i → g
def MW' : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllMapsToHyperbolicTarget fun p _ _ _ g => p = q → ¬ g) ∧ (¬ ForAllMapsToHyperbolicTarget fun p _ k z g => p = q → k → z → g) ∧ (¬ ForAllTowerPoints fun p i _ => p = q → ¬ i) ∧ ¬ ForAllTowerPoints fun p _ g => p = q → g
end ProPGrothendieck.HyperbolicCurves
