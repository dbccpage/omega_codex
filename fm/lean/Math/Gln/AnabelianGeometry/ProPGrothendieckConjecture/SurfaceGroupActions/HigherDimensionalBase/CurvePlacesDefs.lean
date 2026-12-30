import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.DecompositionGroupClosed

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
def CurveIntegralElementsPointsPlaces : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ u, Transcendental (Qb p) u → (∀ z, z ∈ CoordinateIntegralClosure (Qb p) ![u] ↔ ∀ V ∈ X.PP u Set.univ, z ∈ V) ∧
  (∀ x : RationalPoints₂ (Qb p) ![u], ∃ V ∈ X.PP u Set.univ, ∀ a, x a = X.ev V a) ∧
  ∀ V ∈ X.PP u Set.univ, ∀ V' ∈ X.PP u Set.univ, (∀ z ∈ CoordinateIntegralClosure (Qb p) ![u], X.ev V z = 0 ↔ X.ev V' z = 0) → V = V'
def LF : Prop := ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ P i, LiesOverLine P i → ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra k L) (l : CoordinateIntegralClosure k t →ₐ[k] L),
  RingHom.ker l = P ∧ IsTranscendenceBasis k ![l (tA k t i)] ∧ l.range = CoordinateIntegralClosure k ![l (tA k t i)] ∧ ∀ z : L, ∃ a b, l b ≠ 0 ∧ z * l b = l a
def InvariantValuesFiniteType : Prop := ForAllHigherBases fun p _ _ _ W => ∀ (L : Type) [Field L] (l : CoordinateIntegralClosure (Qb p) W.t →+* L), ∃ S : Finset (CoordinateIntegralClosure (Qb p) W.t), (∀ a ∈ S, a.1 ∈ (algebraMap W.F W.Ω).fieldRange) ∧
  ∀ a, a.1 ∈ (algebraMap W.F W.Ω).fieldRange → l a ∈ Subfield.closure (l '' S ∪ Set.range fun c : ℚ_[p] => l (algebraMap (Qb p) _ (algebraMap _ _ c)))
def IsPotentiallyCurveAction {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) : Prop := ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
  SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e ∈ A, ⇑σ = Z.pr e ∧ c = Z.κ e
def ForallActionWithSubgroupConditions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Subgroup Z.E → (_ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (A : Subgroup Z.E)
  (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra (Qb p) Ω] (F : IntermediateField K Ω) (R : Subalgebra K Ω)
  (m : Ideal (integralClosure R Ω)) (π : Z.E →* (Ω ≃ₐ[F] Ω)), (∀ c : ℚ_[p], algebraMap K Ω (algebraMap _ _ c) = algebraMap (Qb p) Ω (algebraMap _ _ c)) →
    (∀ e c, π e (algebraMap (Qb p) Ω c) = algebraMap _ Ω (Z.pr e c)) → (∀ e, StabilisesPoint m (π e) ↔ e ∈ A) → T p Y Z A (IsPotentiallyCompleteCurveFibre p Z.j π m) (HasHodgeTateWeightsZeroOne p Z.j π m) (ActsOnSecondHomologyByCharacter p Z.j π Y.a Y.b) (HasOpenSymplecticImage p Z.j π Y.a Y.b)
def ActionPropertyDictionary : Prop := (ForallActionWithSubgroupConditions fun _ _ _ Z A o w h s => (o ↔ IsPotentiallyCurveAction Z A) ∧ (w ↔ Z.HasWeightsZeroOne₂ A) ∧ (h ↔ ∀ e, Z.H2 e) ∧ (s ↔ Z.HasOpenImage₂) ∧ (HasNoFiniteCyclicOrbit Z.j ↔ Z.HasNoStableCyclicClass ⊤)) ∧ SurfaceActionWeightCriterion.AA fun _ _ _ Z A => IsPotentiallyCurveAction Z A ↔ Z.ExistsTowerActedOn A
def BaseNormalisation : Prop := ∀ (k₀ K k Ω : Type) [Field k₀] [Field K] [Field k] [IsAlgClosed k] [Field Ω] [Algebra k₀ K] [Algebra k₀ k] [Algebra K Ω] [Algebra k Ω] [Algebra.IsAlgebraic k₀ K] [Algebra.IsAlgebraic k₀ k]
  (A : Finset Ω) [Algebra.IsAlgebraic (IntermediateField.adjoin K (A : Set Ω)) Ω], (∀ c : k₀, algebraMap K Ω (algebraMap _ _ c) = algebraMap k Ω (algebraMap _ _ c)) →
    ∃ (d : ℕ) (t : Fin d → Ω), (∀ i, t i ∈ Algebra.adjoin K (A : Set Ω)) ∧ IsTranscendenceBasis k t ∧ (∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω) ∧
      ∀ m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), m.IsMaximal ↔ ∃ x : RationalPoints₂ k t, ∀ y a, y.1 = a.1 → (y ∈ m ↔ x a = 0)
def OperatorsAlongLine : Prop := ForAllHigherBases fun p _ _ Z W => ∀ r : _ →* padicAbsGaloisGroup p, r.comp W.π = Z.pr → ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n]
  (π : E →* (W.Ω ≃ₐ[W.F] W.Ω)) (ρ : E →* Matrix n n ℚ_[p]), Continuous π → IsOpen (π.range : Set (W.Ω ≃ₐ[W.F] W.Ω)) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) →
    (∀ e, (∃ y : RationalPoints₂ (Qb p) W.t, MovesPointTo₃ (π e) id y y) → ρ e = 1) → ∀ P i, LiesOverLine P i → ∀ x ∈ IdealZeroLocus P,
      SurfaceGroupOuterActions.C.operatorComparedAlongFamily (π ⁻¹' (W.De x).map W.π) {B | ∃ y ∈ IdealZeroLocus P, B = π ⁻¹' (W.De y).map W.π} (r ∘ π) ρ
def PuncturedLineTimesAffine : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t (B : Finset ℚ_[p]) (d : ℕ), Transcendental (Qb p) t → 1 ≤ d → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : IsAlgClosed Ω) (i : X.Ω →ₐ[ℚ_[p]] Ω)
  (A : Finset Ω) (F : IntermediateField ℚ_[p] Ω) (ρ : (Ω ≃ₐ[F] Ω) →* X.Au), F = IntermediateField.adjoin ℚ_[p] A ∧ Algebra.IsAlgebraic F Ω ∧ Algebra.trdeg ℚ_[p] F = d ∧ ρ.range = X.PointwiseFixingSubgroup {t} ∧
    (∀ s z, i (ρ s z) = s (i z)) ∧ ∃ v : Ideal (integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω)) Ω) → X.ValuationRings, v '' {m | m.IsMaximal} = X.PP t (algebraMap ℚ_[p] (Qb p) '' B)ᶜ ∧
      ∀ m, m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (StabilisesPoint m s → ρ s • v m = v m) ∧ ((∀ y z : integralClosure (Algebra.adjoin ℚ_[p] (A : Set Ω)) Ω, z.1 = s y → z - y ∈ m) → ρ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃)
end ProPGrothendieck.SurfaceActionLimitTower.M
