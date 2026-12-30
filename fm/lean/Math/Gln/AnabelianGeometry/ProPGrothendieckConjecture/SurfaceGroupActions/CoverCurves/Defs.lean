import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} (S : NodalCurveWithGroup p Q g) (r : Q →* G)
def Ovp {X : ClosedCurveField p} {M : CoordinatisedFunctionField (Qb p)} (e : M.F →ₐ[Qb p] X.Ω) (V : X.ValuationRings) (P : M.FunctionFieldPlace) : Prop := ∀ f, f ∈ P.1 ↔ e f ∈ V
structure UnnodedCoverLayer where
  X : NodalCurve (Qb p)
  V : G →* Equiv.Perm X.V
  P : G →* Equiv.Perm X.Pt
  F : G →* (X.Fn ≃ₐ[RatFunc (Qb p)] X.Fn)
  pv : ∀ γ z, (P γ z).1 = V γ z.1
  fv : ∀ γ f v, F γ f (V γ v) = 0 ↔ f v = 0
  fp : ∀ γ f z, F γ f (P γ z).1 ∈ (P γ z).2.1 ↔ f z.1 ∈ z.2.1
  cm : Q → Fin (S.r + 1) → X.V
  em : ∀ f v, (X.C (cm f v)).F →ₐ[Qb p] S.X.Ω
  pt : Q → Fin (S.r + 1) → S.X.ValuationRings → X.Pt
  sur : ∀ w, ∃ f v, cm f v = w
  eq : ∀ f v f' v', cm f v = cm f' v' ↔ v = v' ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s)
  tx : ∀ f v, em f v (X.C _).x = S.t
  rng : ∀ f v z, z ∈ (em f v).range ↔ ∀ s ∈ S.J r.ker v, s z = z
  mv : ∀ (w : X.Fn) f f' v, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) → s (em f v (w _)) = em f' v (w _)
  pl : ∀ f v V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ w : X.Fn, w (pt f v V).1 ∈ (pt f v V).2.1 ↔ em f v (w _) ∈ V
  ac : ∀ q w f v, em f v (F (r q) w _) = em (q⁻¹ * f) v (w _)
variable {S r}
def NodalLayer.b0 (L : NodalLayer S r) : UnnodedCoverLayer S r := ⟨L.X, L.A.V, L.A.P, L.A.F, L.A.pv, L.A.fv, L.A.fp, L.cm, L.em, L.pt, L.sur, L.eq, L.tx, L.rng, L.mv, L.pl, L.ac⟩
end
def EmbeddedFunctionFieldPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (M : CoordinatisedFunctionField (Qb p)) (e : M.F →ₐ[Qb p] X.Ω), (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃! P, Ovp e V P) ∧ (∀ P, ∃ V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ Ovp e V P) ∧
  (∀ z, z ∈ e.range ↔ ∀ s ∈ X.PointwiseFixingSubgroup (Set.range e), s z = z) ∧ (∃ D : Derivation (Qb p) X.Ω X.Ω, D (e M.x) = 1) ∧ (∀ D : Derivation (Qb p) X.Ω X.Ω, D (e M.x) = 1 → ∀ f, e (dx (Qb p) _ f) = D (e f)) ∧
  IntermediateField.relfinrank (Qb p)⟮e M.x⟯ e.fieldRange = M.deg ∧
  ∀ V P, IsPlaceTrivialOnConstants ℚ_[p] V → Ovp e V P → (∀ V', Ovp e V' P → ∃ s ∈ X.PointwiseFixingSubgroup (Set.range e), s • V = V') ∧ (∀ f ∈ P.1, CoordinatisedFunctionField.ev P f = X.ev V (e f)) ∧
    (∀ f f', P.1.valuation f ≤ P.1.valuation f' ↔ V.valuation (e f) ≤ V.valuation (e f')) ∧ (∃ w, IsUnif P w) ∧ ∀ w, (IsUnif P w ↔ IsUniformiserIn X (Set.range e) V (e w)) ∧
      (IsUnif P w → V.valuation (e w) ≠ 0 ∧ ∀ f, f ≠ 0 → V.valuation (e f) = V.valuation (e w) ^ ord P f)
def VertexFunctionFields : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q G _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) v, (∃ (M : CoordinatisedFunctionField (Qb p)) (e : M.F →ₐ[Qb p] S.X.Ω), e M.x = S.t ∧ Set.range e = S.M v ∧ gen (Qb p) M.F = S.gv v) ∧
  (∀ s, s ∈ S.X.PointwiseFixingSubgroup {z | ∀ s ∈ S.J r.ker v, s z = z} ↔ s ∈ S.J r.ker v) ∧ (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ¬ S.IsMarkedPlaceAtVertex v V → ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s • V = V → S.π v s = 1) ∧ (∀ V, S.IsMarkedPlaceAtVertex v V → V ∈ S.X.PP S.t S.B) ∧
  ∃ (N : CoordinatisedFunctionField (Qb p)) (e : N.F →ₐ[Qb p] S.X.Ω) (H : Subgroup G) (ρ : H →* (N.F ≃ₐ[RatFunc (Qb p)] N.F)), e N.x = S.t ∧ (∀ z, z ∈ e.range ↔ ∀ s ∈ S.J r.ker v, s z = z) ∧
    (∀ γ, γ ∈ H ↔ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r (S.π v s) = γ) ∧ (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), ∀ γ : H, r (S.π v s) = γ → ∀ z, e (ρ γ z) = s (e z)) ∧ IntermediateField.relfinrank (S.M v) e.fieldRange = Nat.card H
def RamificationIndexEqStabilizerIndex : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (N : CoordinatisedFunctionField (Qb p)) (e : N.F →ₐ[Qb p] X.Ω) (M : IntermediateField (Qb p) X.Ω) V u w, e N.x ∈ M → (M : Set X.Ω) ⊆ Set.range e → IsPlaceTrivialOnConstants ℚ_[p] V →
  IsUniformiserIn X M V u → IsUniformiserIn X (Set.range e) V w → (X.PointwiseFixingSubgroup (Set.range e)).relIndex (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V) ≠ 0 ∧ V.valuation u = V.valuation w ^ (X.PointwiseFixingSubgroup (Set.range e)).relIndex (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V)
def OrdResidueByLogDeriv : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (P : M.FunctionFieldPlace) (u : M.F), ord P u ≠ 0 → dx k _ u ≠ 0 ∧ ∀ f, (f ≠ 0 → formOrder₂ P f + 1 = ord P (u * f / dx k _ u)) ∧
  (u * f / dx k _ u ∈ P.1 → placeResidue P f = ord P u * CoordinatisedFunctionField.ev P (u * f / dx k _ u))
def ExistsUnnodedCoverLayer : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ S : NodalCurveWithGroup p Q g, Nonempty (UnnodedCoverLayer S r)
def CoverLayerPointsFromPlaces : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : UnnodedCoverLayer S r), (∀ z, ∃ f v V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ L.pt f v V = z) ∧ ∀ f v V, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ P, Ovp (L.em f v) V P ∧ L.pt f v V = ⟨L.cm f v, P⟩) ∧
  (∀ q, L.P (r q) (L.pt f v V) = L.pt (q * f) v V) ∧ ∀ f' v' V', IsPlaceTrivialOnConstants ℚ_[p] V' → (L.pt f v V = L.pt f' v' V' ↔ v = v' ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) ∧ s • V = V')
def CoverComponentDegrees : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r) f v, L.X.G.dg (L.cm f v) = {γ | L.A.V γ (L.cm f v) = L.cm f v}.ncard * (2 * S.gv v - 2 + Nat.card {b // S.vx b = v})
def CoverLayerFormsCriterion : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r) H, S.IsLayerDualisingSection r.ker H ↔ ∃ w ∈ L.X.W, L.sc w = H
theorem NodalLayer.exists_place_over_layer_point {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} {S : NodalCurveWithGroup p Q g} {r : Q →* G} (L : NodalLayer S r) {f v V} (h : IsPlaceTrivialOnConstants ℚ_[p] V) (e : (L.pt f v V).1 = L.cm f v) :
    ∃ P, Ovp (L.em f v) V P ∧ L.pt f v V = ⟨L.cm f v, P⟩ := by
  classical
  have := L.pl f v V h
  generalize L.pt f v V = z at *
  obtain ⟨a, P⟩ := z
  obtain rfl : a = _ := e
  exact ⟨P, fun y => by simpa using this (Pi.single (M := fun a => (L.X.C a).F) (L.cm f v) y), rfl⟩
end ProPGrothendieck.NodalCurveReduction
