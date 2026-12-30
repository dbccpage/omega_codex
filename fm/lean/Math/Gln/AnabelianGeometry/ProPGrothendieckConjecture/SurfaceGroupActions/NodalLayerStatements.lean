import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.DualisingSheafZeros

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} (S : NodalCurveWithGroup p Q g) (r : Q →* G)
structure NodalLayer where
  X : NodalCurve (Qb p)
  A : X.Ac G
  B : Finset (Qb p)
  cm : Q → Fin (S.r + 1) → X.V
  em : ∀ f v, (X.C (cm f v)).F →ₐ[Qb p] S.X.Ω
  pt : Q → Fin (S.r + 1) → S.X.ValuationRings → X.Pt
  bb : S.B = B
  sur : ∀ w, ∃ f v, cm f v = w
  eq : ∀ f v f' v', cm f v = cm f' v' ↔ v = v' ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s)
  tx : ∀ f v, em f v (X.C _).x = S.t
  rng : ∀ f v z, z ∈ (em f v).range ↔ ∀ s ∈ S.J r.ker v, s z = z
  mv : ∀ (w : X.Fn) f f' v, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) → s (em f v (w _)) = em f' v (w _)
  pl : ∀ f v V, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ w : X.Fn, w (pt f v V).1 ∈ (pt f v V).2.1 ↔ em f v (w _) ∈ V
  nd : ∀ z w, X.NodalPointRelation z w ↔ ∃ f i, s(z, w) = s(pt (f * S.τ i) (S.vx (i, false)) (S.P (i, false)), pt f (S.vx (i, true)) (S.P (i, true)))
  ac : ∀ q w f v, em f v (A.F (r q) w _) = em (q⁻¹ * f) v (w _)
variable {S r} (L : NodalLayer S r)
def NodalLayer.fn (w : L.X.Fn) (f : Q) (v : Fin (S.r + 1)) : S.X.Ω := L.em f v (w _)
def NodalLayer.sc (w : L.X.Fn) (f : Q) (v : Fin (S.r + 1)) : S.X.Ω := algebraMap ℚ_[p] _ (S.u v : ℤ_[p]) * L.fn w f v
def NodalLayer.IsPeriodVectorField {h : ℕ} (x : Ix h → Q) (y : L.X.Pt → Ix h → ℂ_[p]) : Prop := ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∀ α, zC p (S.u v) * sy (y (L.pt f v V)) α = S.cv 1 (NodalCurveWithGroup.hm r.ker x α) f v V
end
def InertiaAtMarkedPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (g : ℕ) (S : NodalCurveWithGroup p Q g) b,
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∃ s, IsCanonicalInertiaGenerator S.X (S.M (S.vx b)) (S.P b) s) ∧ ∀ q, (∃ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s • S.P b = S.P b ∧ S.π (S.vx b) s = q) ↔ ∃ a, S.y b a = q
def NodalLayerExists : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ S : NodalCurveWithGroup p Q g, Nonempty (NodalLayer S r)
def NodalLayerPointsFunctions : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r), (∀ z, ∃ f v V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ L.pt f v V = z) ∧
  (∀ H : Q → _ → S.X.Ω, (∀ f f' v, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) → s (H f v) = H f' v) → ∃! w, L.fn w = H) ∧
  (∀ D : Derivation (Qb p) S.X.Ω S.X.Ω, D S.t = 1 → ∀ w f v, L.fn (NodalCurve.d w) f v = D (L.fn w f v)) ∧ ∀ f v V, IsPlaceTrivialOnConstants ℚ_[p] V → (L.pt f v V).1 = L.cm f v ∧ (∀ q, L.A.P (r q) (L.pt f v V) = L.pt (q * f) v V) ∧
    (∀ f' v' V', IsPlaceTrivialOnConstants ℚ_[p] V' → (L.pt f v V = L.pt f' v' V' ↔ v = v' ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), r f = r (f' * S.π v s) ∧ s • V = V')) ∧ (L.pt f v V ∈ Set.range L.X.nd ↔ S.IsMarkedPlaceAtVertex v V) ∧
    (CoordinatisedFunctionField.LiesOutside (L.pt f v V).2 L.B ↔ V ∈ S.X.PP S.t S.Bᶜ) ∧ ∀ w, L.fn w f v ∈ V → NodalCurve.ev w (L.pt f v V) = S.X.ev V (L.fn w f v)
def NodalLayerDegrees : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q G _ _ _ _ g h r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r), L.X.IsAdmissibleNodalCurve L.B h ∧ (∀ n, HasSizeAtMost S n → L.X.NodalCurveSizeCondition L.B ((n + 1) * Nat.card G)) ∧
  ∀ f v, L.X.G.dg (L.cm f v) = {γ | L.A.V γ (L.cm f v) = L.cm f v}.ncard * (2 * S.gv v - 2 + Nat.card {b // S.vx b = v})
def NodalLayerForms : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r), (∀ H, S.IsLayerDualisingSection r.ker H ↔ ∃ w ∈ L.X.W, L.sc w = H) ∧ ∀ w f v V, IsPlaceTrivialOnConstants ℚ_[p] V → (NodalCurve.NodalVanishesAt w (L.pt f v V) ↔ DualisingSectionVanishesAt S (L.sc w f v) v V) ∧
  ∀ u (D : Derivation (Qb p) S.X.Ω S.X.Ω), D S.t = 1 → IsUniformiserIn S.X (S.M v) V u → w ∈ L.X.W → ¬ NodalCurve.NodalVanishesAt w (L.pt f v V) →
    (S.IsMarkedPlaceAtVertex v V → V.valuation (u * L.sc w f v) = V.valuation (D u)) ∧ (S.IsMarkedPlaceAtVertex v V ∨ V.valuation (L.sc w f v) = V.valuation (D u))
def NodalLayerSheets : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r) (U : NodalSheet L.X L.B), ∃ T : S.SheetDatum r.ker, T.ρ = U.ρ ∧ L.pt T.f T.v T.V = U.P ∧ L.pt T.f T.v '' T.P = U.U
def NodalLayerPeriodVectorsExist : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r x => ∃ c, ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r), ∃ y, L.IsPeriodVectorField x y ∧ Pf p (algebraMap (Qb p) ℂ_[p]) L.X L.B y (S.CocycleValueSpan r.ker x) c
def NodalLayerChowForm : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g h r _ => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r), (∀ (ω : Fin h → _) F, NodalCurve.FormTupleCondition ω → NodalCurve.IsChowForm₂ ω F → ∃ ρ, IsLayerChowData S r (L.sc ∘ ω) ρ F) ∧
  ∀ ω' ρ F, IsLayerChowData (h := h) S r ω' ρ F → ∃ ω, ω' = L.sc ∘ ω ∧ NodalCurve.FormTupleCondition ω ∧ NodalCurve.IsChowForm₂ ω F
def NodalLayerPeriodChowForm : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r x => ∀ (S : NodalCurveWithGroup p Q g) (L : NodalLayer S r) y c F, L.IsPeriodVectorField x y → Pf p (algebraMap (Qb p) ℂ_[p]) L.X L.B y (S.CocycleValueSpan r.ker x) c → IsPulledBackChowForm S r x F → DoubledVariablePolynomialCondition L.X L.B y F
def ChowFormNoRadical : Prop := ForAllNodalCurvesWithForms fun _ _ X h ω => (∀ v, 0 < X.G.dg v) → ∀ F, NodalCurve.IsChowForm₂ ω F → SurfaceActionLimitTower.C.IsFormWithoutRadical (4 * h - 4) F
def OfS : Prop := (SenTheoryCharts.PlaceValuesAndConjugacy → InertiaAtMarkedPoint) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → InertiaAtMarkedPoint → NodalLayerExists) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → NodalLayerPointsFunctions) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → NodalLayerPointsFunctions → NodalLayerDegrees ∧ NodalLayerSheets) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → InertiaAtMarkedPoint → DualisingSheafSections → NodalLayerPointsFunctions → NodalLayerForms) ∧ (SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → PadicSimpsonCocycles.CornerIsLinearForm → PadicSimpsonCocycles.CornerUniformBound → PadicSimpsonCocycles.CocycleSpanRankAndBound → PadicSimpsonCocycles.R1 → PadicSimpsonCocycles.R2 → ChangeOfScale → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerForms → NodalLayerSheets → NodalLayerPeriodVectorsExist) ∧
  (SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → DualisingSheafSections → ReductionCombinedStatement → FormUniquenessStatement → PencilStatement → GraphSumStatement → ChowFormExists₂ → DeepLayerStatement → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerForms → NodalLayerChowForm) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → PeriodStatement → ChowFormUnique → DeepLayerStatement → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerChowForm → NodalLayerPeriodChowForm) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → ChowFormNoRadical) ∧ (DualisingSheafSections → DeepLayerStatement → ChowFormExists₂ → ChowFormNoRadical → NodalLayerExists → NodalLayerDegrees → NodalLayerChowForm → SurfaceActionLimitTower.J.LayerChowDataExists) ∧
  (SurfaceActionLimitTower.A.ST → SeriesGrowthTranscendence.UltrafilterLimitEmbedding → SeriesGrowthTranscendence.CurvesDeterminedBySubspaces → NodalCurveLimits → ChowFormLinearFactors → NodalLayerExists → NodalLayerDegrees → NodalLayerPeriodVectorsExist → NodalLayerPeriodChowForm → SurfaceActionLimitTower.J.ChowFormLimitsAgree)
end ProPGrothendieck.NodalCurveReduction
