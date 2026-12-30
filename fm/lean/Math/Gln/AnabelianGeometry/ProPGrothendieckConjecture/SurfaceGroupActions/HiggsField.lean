import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω)
def IsHiggsFieldAt {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (V : X.ValuationRings) (θ : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop :=
  ∃ (c : AnnulusChart X) (M : CompletedChartRing c) (W : c.Y) (S : Set X.Ω) (d η : Matrix (Fin n) (Fin n) M.A) (D : Derivation (Qb p) X.Ω X.Ω), W.1 = V ∧ V ∈ c.Y0 ∧ S.Finite ∧ D t = 1 ∧ (∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) ∧
    (d.map (M.e W)).det ≠ 0 ∧ θ * d.map (M.e W) = ((X.ev V (D (c.τ 0) / c.τ 0) : Qb p) : ℂ_[p]) • (d * η).map (M.e W) ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) →
      η.map (s • ·) = η ∧ (∀ i j, ‖(c.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧ (ρ s).map M.k * d.map (s • ·) = d * exp ((c.κ s : ℚ_[p]) • η)
def th {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (V : X.ValuationRings) : Matrix (Fin n) (Fin n) ℂ_[p] := Classical.epsilon (IsHiggsFieldAt X t ρ V)
def cr (ψ c : X.Au → ℂ_[p]) (V : X.ValuationRings) : ℂ_[p] := th X t (fun s => !![ψ s, c s; 0, 1]) V 0 1
def IsUniformiserIn (M : Set X.Ω) (V : X.ValuationRings) (u : X.Ω) : Prop := u ∈ M ∧ V.valuation u < 1 ∧ ∀ w ∈ M, V.valuation w < 1 → V.valuation w ≤ V.valuation u
def IsCanonicalInertiaGenerator (M : Set X.Ω) (V : X.ValuationRings) (s : X.Au) : Prop := s ∈ X.PointwiseFixingSubgroup M ∧ s • V = V ∧ ∀ u m r, IsUniformiserIn X M V u → r ^ p ^ m = u → s r = X.c (X.ζ m) * r
def SheetPlacesOverDisc (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω) : Set X.ValuationRings := {W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) | ‖X.ev W b - 1‖ < 1}
def IsSheetOverDisc (B : Set (Qb p)) (J : Set X.Au) (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω) : Prop := ρ ≠ 0 ∧ V ∈ SheetPlacesOverDisc X t V ρ b ∧ (∀ s ∈ J, s b = b) ∧ (∀ z ∈ Metric.closedBall (X.ev V t) ‖ρ‖, z ∉ B ∧
    (∃ W ∈ SheetPlacesOverDisc X t V ρ b, X.ev W t = z) ∧ ∀ W ∈ X.PP t {z}, b ∈ W ∧ (‖X.ev W b‖ < 1 ∨ ‖X.ev W b - 1‖ < 1)) ∧
  ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ W ∈ SheetPlacesOverDisc X t V ρ b, s • W ∈ SheetPlacesOverDisc X t V ρ b → s ∈ J
end
structure NodalCurveWithGroup (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (g : ℕ) where
  X : ClosedCurveField p
  t : X.Ω
  B : Set (Qb p)
  (r k : ℕ)
  M : Fin (r + 1) → IntermediateField (Qb p) X.Ω
  π : Fin (r + 1) → X.Au → Q
  gv : Fin (r + 1) → ℕ
  u : Fin (r + 1) → ℤ_[p]ˣ
  vx : Fin k × Bool → Fin (r + 1)
  P : Fin k × Bool → X.ValuationRings
  e : Fin k × Bool → ℕ
  y : Fin k × Bool → Multiplicative ℤ_[p] →* Q
  τ : Fin k → Q
  tr : Transcendental (Qb p) t
  fin : B.Finite ∧ B.Nonempty
  curveCondition : ∀ v, t ∈ M v ∧ IsFunctionFieldOfGenus (Qb p) (M v) (gv v)
  mul : ∀ v, ∀ s ∈ X.PointwiseFixingSubgroup (M v), ∀ s' ∈ X.PointwiseFixingSubgroup (M v), π v (s * s') = π v s * π v s'
  con : ∀ v (N : OpenSubgroup Q), ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ M v), π v s ∈ N
  et : ∀ v, ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup (M v)
  ker : ∀ v (s : X.PointwiseFixingSubgroup (M v)), π v s = 1 ↔ ∀ N : Subgroup (X.PointwiseFixingSubgroup (M v)), N.Normal → (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∃ j, N.index = p ^ j) →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ b, vx b = v → ∀ s ∈ X.PointwiseFixingSubgroup (M v), s • P b ≠ V) → ∀ s : X.PointwiseFixingSubgroup (M v), s.1 • V = V → s ∈ N) → s ∈ N
  sep : ∀ b b', vx b = vx b' → ∀ s ∈ X.PointwiseFixingSubgroup (M (vx b)), s • P b = P b' → b = b'
  marking₂ : ∀ b, P b ∈ X.PP t B ∧ Continuous (y b) ∧ Function.Injective (y b) ∧ (∀ w, IsUniformiserIn X (M (vx b)) (P b) w → (P b).valuation (t - X.c (X.ev (P b) t)) = (P b).valuation w ^ e b) ∧
    ∀ s, IsCanonicalInertiaGenerator X (M (vx b)) (P b) s → π (vx b) s = y b (.ofAdd (u (vx b) : ℤ_[p]))
  edge : ∀ i a, τ i * y (i, false) a * (τ i)⁻¹ * y (i, true) a = 1
  conn : ∀ φ : Fin (r + 1) → Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) → (∀ v f, ∀ s ∈ X.PointwiseFixingSubgroup (M v), φ v (f * π v s) = φ v f) →
    (∀ i f, φ (vx (i, false)) (f * τ i) = φ (vx (i, true)) f) → ∀ v v' f f', φ v f = φ v' f'
  cnt : ∑ v, gv v + k = g + r
  stb : ∀ v, 3 ≤ 2 * gv v + Nat.card {b // vx b = v}
  sur : ∀ σ : Fin k → Q → ZMod p, (∀ i, IsLocallyConstant (σ i)) → (∀ i f a, σ i (f * y (i, true) a) = σ i f) → ∃ φ : Fin (r + 1) → Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) ∧
    (∀ v f, ∀ s ∈ X.PointwiseFixingSubgroup (M v), φ v (f * π v s) = φ v f) ∧ ∀ i f, φ (vx (i, false)) (f * τ i) - φ (vx (i, true)) f = σ i f
namespace NodalCurveWithGroup
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g h : ℕ} (S : NodalCurveWithGroup p Q g) (O : Subgroup Q) (x : Ix h → Q)
def J (v : Fin (S.r + 1)) : Set S.X.Au := {s | s ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v s ∈ O}
def IsMarkedPlaceAtVertex (v : Fin (S.r + 1)) (V : S.X.ValuationRings) : Prop := ∃ b, S.vx b = v ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s • S.P b = V
def cv (ψ c : Q → ℂ_[p]) (f : Q) (v : Fin (S.r + 1)) (V : S.X.ValuationRings) : ℂ_[p] := cr S.X S.t (fun s => ψ (f * S.π v s * f⁻¹)) (fun s => c (f * S.π v s * f⁻¹)) V
def IsCharacterCocyclePair (ψ c : Q → ℂ_[p]) : Prop := ContinuousOn ψ O ∧ ContinuousOn c O ∧ ψ 1 = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b
def hm (α : Ix h → ℂ_[p]) : Q → ℂ_[p] := Classical.epsilon fun l => IsCharacterCocyclePair O 1 l ∧ l ∘ x = α
def CocycleValueSpan [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (ζ : Ix h → SeriesGrowthTranscendence.Ab) : Submodule ℂ_[p] (Ix h → ℂ_[p]) :=
  Submodule.span _ {w | ∃ ψ c, IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = algebraMap SeriesGrowthTranscendence.Ab _ ∘ ζ ∧ c ∘ x = w ∧ ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv ψ c f v V = 0}
variable (G : Q → Fin (S.r + 1) → S.X.Ω)
def rs (f : Q) (b : Fin S.k × Bool) : ℂ_[p] := S.e b * zC p ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ) * S.X.ev (S.P b) ((S.t - S.X.c (S.X.ev (S.P b) S.t)) * G f (S.vx b))
def IsLayerDualisingSection : Prop := (∀ f v, (∀ o ∈ O, G (o * f) v = G f v) ∧ (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s (G (f * S.π v s) v) = G f v) ∧ (∀ V ∈ S.X.PP S.t S.Bᶜ, G f v ∈ V) ∧
    (∀ V ∈ S.X.PP S.t S.B, ∀ w, w = (S.t - S.X.c (S.X.ev V S.t)) * G f v → w ∈ V ∧ (S.IsMarkedPlaceAtVertex v V ∨ V.valuation w < 1)) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → S.t ∉ V → V.valuation (S.t * G f v) < 1) ∧
  ∀ f i, S.rs G (f * S.τ i) (i, false) + S.rs G f (i, true) = 0
def CornerEqualsForm (α : Ix h → ℂ_[p]) : Prop := ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 (hm O x α) f v V = S.X.ev V (G f v)
def HasSimplePoleBound (η : ℝ) : Prop := ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∃ b ∈ S.B, ‖S.X.ev V (G f v)‖ * ‖S.X.ev V S.t - b‖ ≤ η
structure SheetDatum where
  f : Q
  v : Fin (S.r + 1)
  V : S.X.ValuationRings
  ρ : Qb p
  b : S.X.Ω
  ok : IsSheetOverDisc S.X S.t S.B (S.J O v) V ρ b
variable {S O} (U : S.SheetDatum O)
def SheetDatum.P : Set S.X.ValuationRings := SheetPlacesOverDisc S.X S.t U.V U.ρ U.b
def SheetDatum.IsPointOfComponent (f : Q) (v : Fin (S.r + 1)) (W W' : S.X.ValuationRings) : Prop := v = U.v ∧ ∃ o ∈ O, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), f = o * U.f * S.π v s ∧ s • W = W'
def SheetDatum.IsSheetSymplecticDualVector (y : Ix h → ℂ_[p]) : Prop := ∀ α, sy y α = U.ρ * S.cv 1 (hm O x α) U.f U.v U.V
def HasSimpleZerosInSheets {n : ℕ} (U : Fin n → S.SheetDatum O) (G : Q → Fin (S.r + 1) → S.X.Ω) (α : Ix h → ℂ_[p]) (η : ℝ) : Prop := ‖α‖ ≤ 1 ∧ 0 < η ∧ S.IsLayerDualisingSection O G ∧ S.CornerEqualsForm O x G α ∧
  (∀ j, S.X.ev (U j).V (G (U j).f (U j).v) = 0 ∧ ∀ W ∈ (U j).P, η * ‖S.X.ev W S.t - S.X.ev (U j).V S.t‖ ≤ ‖(U j).ρ‖ ^ 2 * ‖S.X.ev W (G (U j).f (U j).v)‖) ∧
  (∀ j l, ∀ W ∈ (U j).P, ∀ W' ∈ (U l).P, (U l).IsPointOfComponent (U j).f (U j).v W W' → j = l) ∧
  (∀ f v W u (D : Derivation (Qb p) S.X.Ω S.X.Ω), IsPlaceTrivialOnConstants ℚ_[p] W → D S.t = 1 → IsUniformiserIn S.X (S.M v) W u → (S.IsMarkedPlaceAtVertex v W → W.valuation (u * G f v) = W.valuation (D u)) ∧
    (S.IsMarkedPlaceAtVertex v W ∨ W.valuation (G f v) = W.valuation (D u) ∨ ∃ j, (U j).IsPointOfComponent f v W (U j).V))
end NodalCurveWithGroup
def ForallNodalCurveLayers (T : ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (_ : ℝ) (Q : Type) [Group Q] [TopologicalSpace Q] (g h : ℕ), NodalCurveWithGroup p Q g → Subgroup Q → (Ix h → Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]], p ≠ 2 → ∃ c : ℝ, ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (g h : ℕ) (S : NodalCurveWithGroup p Q g) (O : OpenNormalSubgroup Q) (x : Ix h → O), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) →
    h = O.toSubgroup.index * (g - 1) + 1 → T p c Q g h S O.toSubgroup fun i => x i
def CornerIsLinearForm : Prop := ForallNodalCurveLayers fun p _ _ _ _ _ _ _ _ S O x => (∀ α, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm (p := p) O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α) ∧ (∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∃ y, ∀ α, sy y α = S.cv 1 (NodalCurveWithGroup.hm O x α) f v V) ∧
  ∀ α, ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → _), (∀ i, S.IsLayerDualisingSection O (G i)) ∧ ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 (NodalCurveWithGroup.hm O x α) f v V = ∑ i, a i * S.X.ev V (G i f v)
def CornerUniformBound : Prop := ForallNodalCurveLayers fun _ _ _ c _ _ _ _ _ S O x => ∀ (U : S.SheetDatum O) α, ∀ W ∈ U.P, ‖U.ρ‖ * ‖S.cv 1 (NodalCurveWithGroup.hm O x α) U.f U.v W‖ ≤ c * ‖α‖
def CocycleSpanRankAndBound : Prop := ForallNodalCurveLayers fun p _ _ c _ _ _ _ h S O x => Module.finrank ℂ_[p] (S.CocycleValueSpan O x 1) = h ∧ ∀ G η, S.IsLayerDualisingSection O G → S.HasSimplePoleBound G η → ∃ α, ‖α‖ ≤ c * η ∧ S.CornerEqualsForm O x G α
def R2 : Prop := ForallNodalCurveLayers fun p _ _ c _ _ _ _ _ S O x => ∀ (U : S.SheetDatum O) G α y, ‖α‖ ≤ 1 → α ≠ 0 → S.IsLayerDualisingSection O G → S.CornerEqualsForm O x G α → U.IsSheetSymplecticDualVector x y →
  U.V.valuation (G U.f U.v) ≤ U.V.valuation (S.t - S.X.c (S.X.ev U.V S.t)) ^ 2 → HasDoubleZeroRow p α y (S.CocycleValueSpan O x) c
def R1 : Prop := ForallNodalCurveLayers fun p _ _ c _ _ _ _ _ S O x => ∀ n (U : Fin n → S.SheetDatum O) G α η, NodalCurveWithGroup.HasSimpleZerosInSheets x U G α η → Gd p α (S.CocycleValueSpan O x) n c (c / η)
end ProPGrothendieck.PadicSimpsonCocycles
