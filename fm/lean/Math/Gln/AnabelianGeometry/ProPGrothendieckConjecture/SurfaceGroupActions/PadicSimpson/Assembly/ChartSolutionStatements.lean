import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
def IsChartSolution {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (t : X.Ω) (c : AnnulusChart X) (M : CompletedChartRing c) (z : Qb p) {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (W : c.Y) (θ : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop :=
  ∃ (S : Set X.Ω) (d η : Matrix (Fin n) (Fin n) M.A), S.Finite ∧ (d.map (M.e W)).det ≠ 0 ∧ ((X.ev W t - z : Qb p) : ℂ_[p]) • θ * d.map (M.e W) = (d * η).map (M.e W) ∧
    ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ (∀ i j, ‖(c.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧ (ρ s).map M.k * d.map (s • ·) = d * exp ((c.κ s : ℚ_[p]) • η)
def CircleChartsWithDerivation : Prop := ForAllClosedCurveFields fun p _ X => ∀ t, Transcendental (Qb p) t → (∃ D : Derivation (Qb p) X.Ω X.Ω, D t = 1) ∧
  (∀ z r : Qb p, r ≠ 0 → ∃ c : AnnulusChart X, c.g = Polynomial.X ∧ t = X.c z + X.c r * c.τ 0) ∧
  ∀ (c : AnnulusChart X) (z r : Qb p), c.g = Polynomial.X → t = X.c z + X.c r * c.τ 0 → r ≠ 0 ∧ c.Y0 = c.Y ∧ c.Y = X.PP t {w | ‖w - z‖ = ‖r‖} ∧ c.G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ = X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ∧
    ∀ (M : CompletedChartRing c) n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]) (W : c.Y) θ, IsChartSolution t c M z ρ W θ → IsHiggsFieldAt X t ρ W θ
def RestrictionToSmallCircles : Prop := ForAllClosedCurveFields fun p _ X => ∀ t n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]) V θ, IsHiggsFieldAt X t ρ V θ → ∃ ε > 0, ∀ (c : AnnulusChart X) (M : CompletedChartRing c) (W : c.Y) (z r : Qb p),
  c.g = Polynomial.X → t = X.c z + X.c r * c.τ 0 → W.1 = V → ‖r‖ ≤ ε → IsChartSolution t c M z ρ W θ
def OperatorCanonicalOnCircle : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) (n m : ℕ) (η : Matrix (Fin n) (Fin n) M.A) (η' : Matrix (Fin m) (Fin m) M.A) (b : Matrix (Fin n) (Fin m) M.A) (S : Set X.Ω),
  c.g = Polynomial.X → S.Finite → (∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ η'.map (s • ·) = η' ∧
    exp ((c.κ s : ℚ_[p]) • η) * b.map (s • ·) = b * exp ((c.κ s : ℚ_[p]) • η')) →
  η * b = b * η' ∧ ∃ T ⊆ c.UnramifiedElements, T.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → b.map (s • ·) = b
def ChartValueComparison : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → ∀ V ∈ X.PP t Bᶜ,
  ∀ J' m (ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]) (P : Matrix (Fin m) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J' ρ' → AutomorphismCondition X (fun s => P * ρ s = ρ' s * P) → P * th X t ρ V = th X t ρ' V * P
def ChartValueAutomorphismProperty : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → ∀ V ∈ X.PP t Bᶜ,
  ∀ s : X.Au, zC p (X.χ s) • th X (s t) (fun g => (ρ (s⁻¹ * g * s)).map (X.res s • ·)) (s • V) = (th X t ρ V).map (X.res s • ·)
def ChartValueCharacterProperty : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → ∀ V ∈ X.PP t Bᶜ,
  ∀ (l : X.Au → ℂ_[p]) (N : Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → AutomorphismCondition X (fun s => ρ s = exp (l s • N)) → th X t ρ V = cr X t 1 l V • N
def HomomorphismsWithGivenValues : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h _ O x => (∀ α : Ix h → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α ∧ ∀ a ∈ O, ‖NodalCurveWithGroup.hm O x α a‖ ≤ ‖α‖ ∧
    ∀ (u : ℂ_[p]) β, NodalCurveWithGroup.hm O x (u • α + β) a = u * NodalCurveWithGroup.hm O x α a + NodalCurveWithGroup.hm O x β a) ∧
  (∀ ψ c ψ' c' : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c' → ψ ∘ x = ψ' ∘ x → c ∘ x = c' ∘ x → ∀ a ∈ O, ψ a = ψ' a ∧ c a = c' a) ∧
  (∀ d w : Ix h → ℂ_[p], ‖d‖ < 1 → sy d w = 0 → ∃ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = d + 1 ∧ c ∘ x = w ∧ ∀ a ∈ O, ‖ψ a - 1‖ ≤ ‖d‖ ∧ ‖c a‖ ≤ ‖w‖) ∧
  ∀ (α : Ix h → ℂ_[p]) (v : Ix h → PowerSeries ℂ_[p]), sy (dd α 1) v = 0 → ∃ c₀ c₁, Z2 O (NodalCurveWithGroup.hm O x α) c₀ c₁ ∧ ∀ i, c₀ (x i) = (v i).coeff 0 ∧ c₁ (x i) = (v i).coeff 1
theorem hf_of (a : ChartValueComparison) (b : ChartValueAutomorphismProperty) (c : ChartValueCharacterProperty) : FieldNaturality := fun p _ X h t B J n ρ hρ V hV => ⟨a p X h t B J n ρ hρ V hV, b p X h t B J n ρ hρ V hV, c p X h t B J n ρ hρ V hV⟩
end ProPGrothendieck.PadicSimpsonCocycles
