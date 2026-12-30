import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
def NormOffFiniteFibres : Prop := ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) (a : M.A) (m : ℝ), (∀ᶠ z in cofinite, ∀ W : c.Y, X.ev W (c.τ 0) = z → ‖M.e W a‖ ≤ m) → ‖a‖ ≤ m
def BoundaryPlacesOnCharts : Prop := ForAllClosedCurveFields fun _ _ X => ∀ t B n (c : Fin n → AnnulusChart X), SenTheoryCharts.ChartsCoverLine t B c → ∀ V w w', IsParameterWithDlog t B V w w' → ∃ i, V ∈ (c i).Y
def FieldOnChart : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]) (a : Qb p), IsUnramifiedContinuousRep X t B J ρ → J ≤ X.PointwiseFixingSubgroup {t} → c.Y0 ⊆ X.PP t Bᶜ →
  (∃ b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) → ∃ Θ : Matrix (Fin n) (Fin n) M.A,
  (∀ W : c.Y, W.1 ∈ c.Y0 → Θ.map (M.e W) = ((X.ev W t - a : Qb p) : ℂ_[p]) • th X t ρ W) ∧ (∀ s : c.G, s.1 ∈ J → (ρ s).map M.k * Θ.map (s • ·) = Θ * (ρ s).map M.k) ∧
  ∀ (W : c.Y) (r : ℕ → X.Ω) w', IsParameterWithDlog t B W (r 0) w' → (∀ m, r (m + 1) ^ p = r m) → ∀ s ∈ J, ∀ x, s • W.1 = W.1 → X.Km r s x →
    ∃ N : ℕ, N ≠ 0 ∧ ρ s ^ N = exp ((N * zC p x * X.ev W (w' / (t - X.c a))) • Θ.map (M.e W))
def KummerCocyclesFixedFields : Prop := ForAllClosedCurveFields fun p _ X => (∀ w, ∃ r : ℕ → X.Ω, r 0 = w ∧ ∀ m, r (m + 1) ^ p = r m) ∧ (∀ r : ℕ → X.Ω, r 0 ≠ 0 → (∀ m, r (m + 1) ^ p = r m) → ∀ s ∈ X.PointwiseFixingSubgroup (insert (r 0) X.ConstantField₃), (∃! x, X.Km r s x) ∧
    (∀ s' x x', X.Km r s x → X.Km r s' x' → X.Km r (s * s') (x + x')) ∧ (∀ x (n : ℕ), X.Km r s x → X.Km r (s ^ n) (n * x)) ∧
    ∀ (r' : ℕ → X.Ω) V (k : ℤ) x, (∀ m, r' (m + 1) ^ p = r' m) → s (r' 0) = r' 0 → IsPlaceTrivialOnConstants ℚ_[p] V → s • V = V → V.valuation (r' 0) = V.valuation (r 0) ^ k → X.Km r s x → X.Km r' s (k * x)) ∧
  ∀ t (J : Subgroup X.Au), Transcendental (Qb p) t → J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) → AutomorphismCondition X (· ∈ J) → J.relIndex (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) ≠ 0 ∧
    ∃ L : IntermediateField (Qb p) X.Ω, L.FG ∧ X.PointwiseFixingSubgroup L = J ∧ (L : Set X.Ω) = {x | ∀ s ∈ J, s x = x} ∧ ∀ M : IntermediateField (Qb p) X.Ω, t ∈ M → X.PointwiseFixingSubgroup M = J → M = L
def InertiaGeneration : Prop := ForAllClosedCurveFields fun p _ X => ∀ (M : IntermediateField (Qb p) X.Ω) t, t ∈ M → Transcendental (Qb p) t → AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M) → ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ u, IsUniformiserIn X M V u) ∧ (∃ s, IsCanonicalInertiaGenerator X M V s) ∧
  ∀ u, IsUniformiserIn X M V u → u ≠ 0 ∧ (∀ f ∈ M, f ≠ 0 → ∃ k : ℤ, V.valuation f = V.valuation u ^ k) ∧ ∀ w ∈ M, ∀ e : ℕ, V.valuation w = V.valuation u ^ e →
    (∀ s (r : ℕ → X.Ω), IsCanonicalInertiaGenerator X M V s → r 0 = w → (∀ m, r (m + 1) ^ p = r m) → X.Km r s e) ∧ (e ≠ 0 →
      (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V).relIndex (X.PointwiseFixingSubgroup (insert w X.ConstantField₃) ⊓ MulAction.stabilizer _ V) = e ∧
      ∀ r, r ^ e = w → ∀ s ∈ X.PointwiseFixingSubgroup (insert w X.ConstantField₃), s • V = V → (s ∈ X.PointwiseFixingSubgroup M ↔ s r = r))
def InertiaAtMarkedPoints : Prop := ForallNodalCurveLayers fun p _ _ _ _ _ _ _ _ S _ _ => ∀ b, S.e b ≠ 0 ∧ (∀ a, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s • S.P b = S.P b ∧ S.π (S.vx b) s = S.y b a) ∧
  ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s • S.P b = S.P b → ∃ a : ℤ_[p], S.π (S.vx b) s = S.y b (.ofAdd (S.u (S.vx b) * a)) ∧
    ∀ r : ℕ → S.X.Ω, r 0 = S.t - S.X.c (S.X.ev (S.P b) S.t) → (∀ m, r (m + 1) ^ p = r m) → S.X.Km r s (S.e b * a)
def ForAllAnalyticSimplePoleForms (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → Subgroup X.Au → (X.ValuationRings → ℂ_[p]) → ∀ (n : ℕ) (c : Fin n → AnnulusChart X) (M : ∀ i, CompletedChartRing (c i)), (Fin n → Qb p) → (∀ i, (M i).A) → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ t B J (φ : X.ValuationRings → ℂ_[p]) n (c : Fin n → AnnulusChart X) (M : ∀ i, CompletedChartRing (c i)) (a : Fin n → Qb p) (θ : ∀ i, (M i).A), IsUnramifiedContinuousRep X t B J (n := 0) 1 → J ≤ X.PointwiseFixingSubgroup {t} → SenTheoryCharts.ChartsCoverLine t B c → (∀ i, IsNearestPoint t B (c i) (a i)) → (∀ s ∈ J, ∀ V ∈ X.PP t Bᶜ, φ (s • V) = φ V) →
    (∀ i (W : (c i).Y), W.1 ∈ (c i).Y0 → (M i).e W (θ i) = ((X.ev W t - a i : Qb p) : ℂ_[p]) * φ W) → T p X t B J φ n c M a θ
def SimplePoleFormAlgebraic : Prop := ForAllAnalyticSimplePoleForms fun p _ X t _ J φ _ _ _ _ _ => ∃ (m : ℕ) (u : Fin m → ℂ_[p]) (G : Fin m → X.Ω), (∀ k, ∀ s ∈ J, s (G k) = G k) ∧
  ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, φ V = ∑ k, u k * X.ev V (G k)
def SimplePoleFormDecomposition : Prop := ForAllAnalyticSimplePoleForms fun p _ X t B J φ _ c M a θ => ∃ (m : ℕ) (u : Fin m → ℂ_[p]) (G : Fin m → X.Ω), (∀ k, ChartFunctionCondition t B J (G k)) ∧ (∀ V ∈ X.PP t Bᶜ, φ V = ∑ k, u k * X.ev V (G k)) ∧
  ∀ i (W : (c i).Y), (M i).e W (θ i) = ∑ k, u k * X.ev W ((t - X.c (a i)) * G k)
end ProPGrothendieck.PadicSimpsonCocycles
