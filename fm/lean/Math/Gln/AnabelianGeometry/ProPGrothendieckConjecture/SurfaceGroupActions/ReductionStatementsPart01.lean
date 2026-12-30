import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HiggsField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) (J : Subgroup X.Au)
def IsUnramifiedContinuousRep {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := Transcendental (Qb p) t ∧ B.Finite ∧ J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ρ 1 = 1 ∧ (∀ s ∈ J, ∀ s' ∈ J, ρ (s * s') = ρ s * ρ s') ∧
  (∀ ε > 0, ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s ∈ J ∧ ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε) ∧ ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J ∧ ρ s = 1
def AutomorphismCondition (P : X.Au → Prop) : Prop := ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), P s
variable {X} (c : AnnulusChart X)
def IsNearestPoint (a : Qb p) : Prop := a ∈ B ∧ (∃ b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) ∧ ∀ V ∈ c.Y0, ∀ b ∈ B, ‖X.ev V t - a‖ ≤ ‖X.ev V t - b‖
def ModelElementCondition (M : CompletedChartRing c) (a : M.A) : Prop := ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → s • a = a
def IsChartInSheetDisc (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω) : Prop := IsSheetOverDisc X t B J V ρ b ∧ J ≤ X.PointwiseFixingSubgroup {t} ∧ IsUnramifiedContinuousRep X t B J (n := 0) 1 ∧
  ∃ z r : Qb p, ‖z - X.ev V t‖ ≤ ‖ρ‖ ∧ ‖r‖ ≤ ‖ρ‖ ∧ t = X.c z + X.c r * c.τ 0
def ChartRingElementCondition (M : CompletedChartRing c) (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω) (ε : M.A) : Prop := IsChartInSheetDisc t B J c V ρ b ∧ ∀ W : c.Y, (W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W ε = 1) ∧ (W.1 ∉ SheetPlacesOverDisc X t V ρ b → M.e W ε = 0)
def IsOpenUnramifiedOnChart : Prop := J ≤ c.G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ∃ S ⊆ c.UnramifiedElements, S.Finite ∧ c.G ⊓ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) ≤ J
def IsParameterWithDlog (V : X.ValuationRings) (w w' : X.Ω) : Prop := (V ∈ X.PP t B ∧ w = t - X.c (X.ev V t) ∧ w' = w) ∨ (IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∉ V ∧ w = t⁻¹ ∧ w' = -t)
def ChartFunctionCondition (G : X.Ω) : Prop := (∀ s ∈ J, s G = G) ∧ (∀ V ∈ X.PP t Bᶜ, G ∈ V) ∧ ∀ V w w', IsParameterWithDlog t B V w w' → w' * G ∈ V
def PlaceFunctionBoundCondition (φ : X.ValuationRings → ℂ_[p]) (η : ℝ) : Prop := ∀ V ∈ X.PP t Bᶜ, ∃ b ∈ B, ‖φ V‖ * ‖X.ev V t - b‖ ≤ η
def IsContinuousMatrixCocycle₂ (M : CompletedChartRing c) {n : ℕ} (u : c.G → Matrix (Fin n) (Fin n) M.A) : Prop := (∀ s s' : c.G, s.1 ∈ J → s'.1 ∈ J → u (s * s') = u s * (u s').map (s • ·)) ∧
  ∀ δ > 0, ∃ S ⊆ c.UnramifiedElements, S.Finite ∧ ∀ s : c.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup S → ∀ i j, ‖(u s - 1) i j‖ ≤ δ
end
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [NormedCommRing A] [MulSemiringAction G A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]
  (κ : G → ℤ_[p]) χ k H 𝒩, p ≠ 2 → TateSenConditions p (⊤ : Subring A) κ χ k 0 H 𝒩 → (∀ a β : A, (∀ s : G, s • β = β ∧ s • a - a = (κ s : ℚ_[p]) • β) → β = 0) ∧ ∀ (u : G → A) (δ : ℝ), (∀ s t, u (s * t) = u s + s • u t) → IsContinuousAtOne 𝒩 u →
    (∀ s, ‖u s‖ ≤ δ) → ∃ a β, ‖a‖ ≤ p ^ 6 * δ ∧ ‖β‖ ≤ p ^ (k + 6) * δ ∧ ∀ s : G, s • β = β ∧ u s = s • a - a + (κ s : ℚ_[p]) • β
def ChartReductionStatement : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)), Transcendental (Qb p) t → B.Finite → B.Nonempty → ∃ (n : ℕ) (c : Fin n → AnnulusChart X), SenTheoryCharts.ChartsCoverLine t B c ∧ ∀ i, ∃ a, IsNearestPoint t B (c i) a
def RestrictionSmallCharts : Prop := ForAllClosedCurveFields fun p _ X => (∀ (c c' : AnnulusChart X) (M : CompletedChartRing c) (M' : CompletedChartRing c') (i : c'.Y ⊆ c.Y), c.UnramifiedElements ⊆ c'.UnramifiedElements → ∃ r : M.A →+* M'.A, ∀ W a, M'.e W (r a) = M.e ⟨W.1, i W.2⟩ a) ∧
  (∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → J ≤ X.PointwiseFixingSubgroup {t} → (∀ V ∈ X.PP t Bᶜ, ∃ r b, IsSheetOverDisc X t B J V r b) ∧ ∀ (c : AnnulusChart X) (M : CompletedChartRing c), c.Y0 ⊆ X.PP t Bᶜ →
    (∃ a b : Qb p, t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) → IsOpenUnramifiedOnChart J c ∧ IsContinuousMatrixCocycle₂ J c M fun s => (ρ s).map M.k) ∧
  ∀ t B J V r b, IsSheetOverDisc X t B J V r b → ∀ W ∈ SheetPlacesOverDisc X t V r b, ∀ r', r' ≠ 0 → ‖r'‖ ≤ ‖r‖ → IsSheetOverDisc X t B J W r' b
def DL : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) (r : ℕ → X.Ω) (a b : Qb p), (∀ m, r (m + 1) ^ p = r m) → r 0 = X.c a + X.c b * c.τ 0 → r 0 ≠ 0 → (r 0)⁻¹ ∈ c.Rb →
  ∃ u : M.A, ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ∀ x : ℤ_[p], X.Km r s x → M.k (zC p x) = s • u - u + (c.κ s : ℚ_[p]) • M.j (X.c b * c.τ 0 / r 0)
def FieldOnChart₂ : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) J n (u : _ → Matrix (Fin n) (Fin n) M.A), IsOpenUnramifiedOnChart J c → IsContinuousMatrixCocycle₂ J c M u → ∃ (d : (Matrix (Fin n) (Fin n) M.A)ˣ) (η : Matrix (Fin n) (Fin n) M.A) (S : Set X.Ω),
  S ⊆ c.UnramifiedElements ∧ c.IsFiniteStableSet S ∧ (∀ i j, ‖(d.1 - 1) i j‖ < 1) ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → s.1 ∈ J ∧
    η.map (s • ·) = η ∧ (∀ i j, ‖(c.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧ u s * d.1.map (s • ·) = d.1 * exp ((c.κ s : ℚ_[p]) • η)
def DivisionStatement : Prop := ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) J, IsOpenUnramifiedOnChart J c → ∀ f ∈ c.Rb, f ≠ 0 → (∀ s ∈ J, s f = f) →
  (∀ (k : c.G → M.A) b, IsContinuousMatrixCocycle₂ J c M (fun s => !![1, k s; 0, 1]) → (∀ s : c.G, s.1 ∈ J → M.j f * k s = s • b - b) → ∃ a, ∀ s : c.G, s.1 ∈ J → k s = s • a - a) ∧
  ∀ a : M.A, (∀ s : c.G, s.1 ∈ J → s • a = a) → (∀ W : c.Y, X.ev W f = 0 → M.e W a = 0 ∧ IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) → M.j f ∣ a
def FirstAuxiliaryReduction : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → ∀ V ∈ X.PP t Bᶜ, ∃! θ, IsHiggsFieldAt X t ρ V θ
def FieldNaturality : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → ∀ V ∈ X.PP t Bᶜ,
  (∀ J' m (ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]) (P : Matrix (Fin m) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J' ρ' → AutomorphismCondition X (fun s => P * ρ s = ρ' s * P) → P * th X t ρ V = th X t ρ' V * P) ∧
  (∀ s : X.Au, zC p (X.χ s) • th X (s t) (fun g => (ρ (s⁻¹ * g * s)).map (X.res s • ·)) (s • V) = (th X t ρ V).map (X.res s • ·)) ∧
  ∀ (l : X.Au → ℂ_[p]) (N : Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → AutomorphismCondition X (fun s => ρ s = exp (l s • N)) → th X t ρ V = cr X t 1 l V • N
def FX : Prop := ForAllCharts₂ fun p _ X c => ∀ M : CompletedChartRing c, (∀ (a : M.A) (δ : ℝ), 0 < δ → (∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ‖s • a - a‖ ≤ δ) → ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ p ^ 8 * δ) ∧
  (c.g = Polynomial.X → ∀ a, ModelElementCondition c M a → (∀ z : ℂ_[p], ‖z‖ = 1 → ∃ w a', ModelElementCondition c M a' ∧ ‖a'‖ ≤ ‖a‖ ∧ a = M.k w + (M.j (c.τ 0) - M.k z) * a') ∧
    (a ≠ 0 → ∃ (l : List ℂ_[p]) (u : M.Aˣ), (∀ z ∈ l, ‖z‖ = 1) ∧ a = (l.map fun z => M.j (c.τ 0) - M.k z).prod * u ∧ ∀ W, ‖M.e W u‖ = ‖a‖))
def LevelZeroOnSheet : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) t B J V ρ b, (IsChartInSheetDisc t B J c V ρ b → ∃ ε, ChartRingElementCondition t B J c M V ρ b ε) ∧ ∀ ε, ChartRingElementCondition t B J c M V ρ b ε →
  (∀ a : M.A, (∀ s : c.G, s.1 ∈ J → ε * s • a = ε * a) → ∃ a', ModelElementCondition c M a' ∧ ε * a' = ε * a ∧ ‖a'‖ ≤ ‖ε * a‖) ∧
  (∀ (k : c.G → M.A) (δ : ℝ), IsContinuousMatrixCocycle₂ J c M (fun s => !![1, k s; 0, 1]) → (∀ s : c.G, s.1 ∈ J → ‖ε * k s‖ ≤ δ) → ∃ a β, ‖a‖ ≤ p ^ 6 * δ ∧ ‖β‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M β ∧
    ∀ s : c.G, s.1 ∈ J → ε * k s = ε * (s • a - a + (c.κ s : ℚ_[p]) • β)) ∧
  ∀ n (u : _ → Matrix (Fin n) (Fin n) M.A) (δ : ℝ), 0 ≤ δ → δ * p ^ 12 ≤ 1 → IsContinuousMatrixCocycle₂ J c M u → (∀ s : c.G, s.1 ∈ J → ∀ i j, ‖ε * (u s - 1) i j‖ ≤ δ) → ∃ d η : Matrix (Fin n) (Fin n) M.A,
    (∀ i j, ‖(d - 1) i j‖ ≤ p ^ 6 * δ ∧ ‖η i j‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M (η i j)) ∧ ∀ s : c.G, s.1 ∈ J → ε • (u s * d.map (s • ·)) = ε • (d * exp ((c.κ s : ℚ_[p]) • η))
def CircleLineUnitGenerator : Prop := ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) t B J V ρ b ε (u : c.G → M.A) (e₀ : M.A) (S : Set X.Ω), c.g = Polynomial.X → ChartRingElementCondition t B J c M V ρ b ε → IsContinuousMatrixCocycle₂ J c M (fun s => !![u s]) → S.Finite → S ⊆ c.UnramifiedElements →
  (∀ W, ‖M.e W e₀‖ = 1 ∧ ∀ s : c.G, s.1 ∈ J → ‖M.e W (u s)‖ = 1) → (∀ s : c.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup S → ε * (u s * s • e₀) = ε * e₀) →
  ∃ e : M.Aˣ, (∀ W, ‖M.e W e‖ = 1) ∧ ∀ s : c.G, s.1 ∈ J → ε * (u s * s • e.1) = ε * e
def GG : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B (J : Subgroup X.Au) V ρ b (ψ c : X.Au → ℂ_[p]), IsSheetOverDisc X t B J V ρ b → J ≤ X.PointwiseFixingSubgroup {t} → IsUnramifiedContinuousRep X t B J (fun s => !![ψ s, c s; 0, 1]) → (∀ s ∈ J, ‖c s‖ ≤ 1) →
  (∀ W ∈ SheetPlacesOverDisc X t V ρ b, ‖ρ‖ * ‖th X t (fun s => !![ψ s]) W 0 0‖ * p ^ 12 ≤ 1) → ∀ W ∈ SheetPlacesOverDisc X t V ρ b, ‖ρ‖ * ‖cr X t ψ c W‖ ≤ p ^ 12
def SumOfResidues₃ : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Finset (Qb p)) n (c : Fin n → AnnulusChart X) (φ : X.ValuationRings → ℂ_[p]) (r : Qb p → ℂ_[p]) (r' : ℂ_[p]) (δ ρ : ℝ), SenTheoryCharts.ChartsCoverLine t B c → 0 < ρ →
  (∀ i, ∃ a, IsNearestPoint t B (c i) a ∧ ∃ f ∈ (Qb p)⟮t⟯, (c i).IsApproximatedBy₂ (fun V => (X.ev V t - a : Qb p) * φ V) δ f) → (∀ V ∈ X.PP t (B : Set _)ᶜ, (ρ⁻¹ ≤ ‖X.ev V t‖ → ‖X.ev V t * φ V - r'‖ ≤ δ) ∧
    ∀ b ∈ B, ‖X.ev V t - b‖ ≤ ρ → ‖(X.ev V t - b : Qb p) * φ V - r b‖ ≤ δ) → ‖∑ b ∈ B, r b - r'‖ ≤ δ
def CornerIsLogarithmicForm : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J (l : X.Au → ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → J ≤ X.PointwiseFixingSubgroup {t} → B.Nonempty → ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → X.Ω), (∀ i, ChartFunctionCondition t B J (G i)) ∧
  (∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = ∑ i, a i * X.ev V (G i)) ∧ ∀ V (r : ℕ → X.Ω) w', IsParameterWithDlog t B V (r 0) w' → (∀ m, r (m + 1) ^ p = r m) → ∀ s ∈ J, ∀ x, s • V = V → X.Km r s x →
    l s = zC p x * ∑ i, a i * X.ev V (w' * G i)
def ReciprocityStatement : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B (M : IntermediateField (Qb p) X.Ω) (l l' c : X.Au → ℂ_[p]) η n (V : Fin n → X.ValuationRings) (s : Fin n → X.Au), t ∈ M → B.Nonempty →
  IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s, c s; 0, 1, l' s; 0, 0, 1]) → (∀ s ∈ X.PointwiseFixingSubgroup M, ‖l s‖ ≤ 1) → (∀ W ∈ X.PP t Bᶜ, cr X t 1 l W = 0) → PlaceFunctionBoundCondition t B (cr X t 1 l') η →
  (∀ i, IsCanonicalInertiaGenerator X M (V i) (s i) ∧ ∃ w w', IsParameterWithDlog t B (V i) w w') → (∀ W w w', IsParameterWithDlog t B W w w' → ∃! i, ∃ g ∈ X.PointwiseFixingSubgroup M, g • V i = W) → ‖∑ i, c (s i)‖ ≤ p ^ 8 * η
def FV : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B (M : IntermediateField (Qb p) X.Ω) g, t ∈ M → B.Nonempty → IsFunctionFieldOfGenus (Qb p) M g → IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (n := 0) 1 →
  (∀ G η, ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) G → PlaceFunctionBoundCondition t B (X.ev · G) η → ∃ l : X.Au → ℂ_[p], IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s; 0, 1]) ∧ (∀ s ∈ X.PointwiseFixingSubgroup M, ‖l s‖ ≤ p ^ 9 * η) ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = X.ev V G) ∧
  ∃ e : Fin g → X.Au → ℂ_[p], LinearIndependent ℂ_[p] (fun i (s : X.PointwiseFixingSubgroup M) => e i s) ∧ ∀ l : X.Au → ℂ_[p],
    (IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s; 0, 1]) ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = 0) ↔ ∃ a : Fin g → ℂ_[p], ∀ s ∈ X.PointwiseFixingSubgroup M, l s = ∑ i, a i * e i s
def CocyclesWithGivenValues : Prop := ∀ (p h : ℕ) [Fact p.Prime] (O R : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [TotallyDisconnectedSpace O] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  (x : Ix h → O) (d w : Ix h → R), (∀ U : OpenSubgroup O, ∃ e, U.toSubgroup.index = p ^ e) → IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) → ‖(1 : R)‖ ≤ 1 → ‖(p : R)‖ < 1 → ‖d‖ < 1 → sy d w = 0 →
  Dense (Subgroup.closure (Set.range x) : Set O) ∧ ∃ ψ c : O → R, Continuous ψ ∧ Continuous c ∧ ψ ∘ x = d + 1 ∧ c ∘ x = w ∧ ∀ a, ‖ψ a - 1‖ ≤ ‖d‖ ∧ ‖c a‖ ≤ ‖w‖ ∧ ∀ b, ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b
def CornerAnalyticAlongLine : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J (l : X.Au → ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → J ≤ X.PointwiseFixingSubgroup {t} → (∀ s ∈ J, ‖l s‖ * p ≤ 1) → ∀ V ∈ X.PP t Bᶜ, ∀ c : X.Au → PowerSeries ℂ_[p],
  (∀ s ∈ J, Bd 1 1 (c s) ∧ ∀ s' ∈ J, c (s * s') = c s + ex (l s) * c s') → (∀ δ > 0, AutomorphismCondition X fun s => Bd 1 δ (c s)) → (∀ W ∈ X.PP t Bᶜ, ∀ s ∈ J, s • W = W → c s = 0) → ∃ E M, Bd 1 M E ∧
    (∀ z : ℂ_[p], ‖z‖ < 1 → cr X t (fun s => exp (z * l s)) (fun s => ∑' k, (c s).coeff k * z ^ k) V = ∑' k, E.coeff k * z ^ k) ∧
    E.coeff 1 = th X t (fun s => !![1, 0, (c s).coeff 0; l s, 1, (c s).coeff 1; 0, 0, 1]) V 1 2
def ZeroOrderStatement : Prop := ForAllClosedCurveFields fun _ _ X => ∀ t B (J : Subgroup X.Au) V ρ b G (M : ℝ) (e : ℕ), IsUnramifiedContinuousRep X t B J (n := 0) 1 → J ≤ X.PointwiseFixingSubgroup {t} → IsSheetOverDisc X t B J V ρ b → (∀ s ∈ J, s G = G) → (∀ W ∈ X.PP t Bᶜ, G ∈ W) →
  (∀ W ∈ SheetPlacesOverDisc X t V ρ b, ‖X.ev W G‖ ≤ M) → V.valuation G ≤ V.valuation (t - X.c (X.ev V t)) ^ e →
  ∀ W ∈ SheetPlacesOverDisc X t V ρ b, ‖X.ev W G‖ * ‖ρ‖ ^ e ≤ M * ‖X.ev W t - X.ev V t‖ ^ e
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g h : ℕ} {S : NodalCurveWithGroup p Q g} (O : Subgroup Q)
def Z2 (l c c' : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ NodalCurveWithGroup.IsCharacterCocyclePair O 1 c ∧ ContinuousOn c' O ∧ ∀ a ∈ O, ∀ b ∈ O, c' (a * b) = c' a + c' b + l a * c b
variable {O}
def jb (U : S.SheetDatum O) (l c c' : Q → ℂ_[p]) (i : Fin 3) : ℂ_[p] := U.ρ * th S.X S.t (fun s => (fun a => !![1, 0, c a; l a, 1, c' a; 0, 0, 1]) (U.f * S.π U.v s * U.f⁻¹)) U.V i 2
end
def SecondAuxiliaryReduction : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h S O x => (∀ (l : Q → _ → S.X.Au → ℂ_[p]) (η : ℝ), 0 ≤ η → (∀ f v, (∀ δ > 0, AutomorphismCondition S.X fun s => ‖l f v s‖ ≤ δ) ∧ ∀ s ∈ S.J O v, ‖l f v s‖ ≤ η ∧ (∀ s' ∈ S.J O v, l f v (s * s') = l f v s + l f v s') ∧
      (∀ o ∈ O, l (o * f) v s = l f v s) ∧ (∀ a ∈ S.X.PointwiseFixingSubgroup (S.M v), l (f * S.π v a) v s = l f v (a * s * a⁻¹)) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → s • V = V → S.IsMarkedPlaceAtVertex v V ∨ l f v s = 0) →
    (∀ f i, ∀ s ∈ S.J O (S.vx (i, false)), ∀ s' ∈ S.J O (S.vx (i, true)), s • S.P (i, false) = S.P (i, false) → S.τ i * S.π (S.vx (i, false)) s * (S.τ i)⁻¹ = S.π (S.vx (i, true)) s' → s' • S.P (i, true) = S.P (i, true) →
      l (f * S.τ i) (S.vx (i, false)) s = l f (S.vx (i, true)) s') → ∃ α, ‖α‖ ≤ η ∧ ∀ f v, ∀ s ∈ S.J O v, NodalCurveWithGroup.hm O x α (f * S.π v s * f⁻¹) = l f v s) ∧
  ∃ (n : ℕ) (f : Fin n → Q) (v : Fin n → _) (γ : _ → ℕ) (L : _ → IntermediateField (Qb p) S.X.Ω) (K : Submodule ℂ_[p] (Ix h → ℂ_[p])), (∀ v, (S.X.PointwiseFixingSubgroup (L v) : Set _) = S.J O v ∧ IsFunctionFieldOfGenus (Qb p) (L v) (γ v)) ∧
    (∀ f' v', ∃! i, v i = v' ∧ ∃ o ∈ O, ∃ a ∈ S.X.PointwiseFixingSubgroup (S.M v'), f' = o * f i * S.π v' a) ∧ (∀ α, α ∈ K ↔ ∀ f v, ∀ s ∈ S.J O v, NodalCurveWithGroup.hm O x α (f * S.π v s * f⁻¹) = 0) ∧ Module.finrank ℂ_[p] K + ∑ i, γ (v i) = h
def ReductionRowsStatement : Prop := ForallNodalCurveLayers fun p _ _ c _ _ _ _ _ S O x => ∀ (U : S.SheetDatum O) α y (e : ℕ), ‖α‖ ≤ 1 → α ≠ 0 → U.IsSheetSymplecticDualVector x y →
  (∀ W ∈ U.P, ‖S.cv 1 (NodalCurveWithGroup.hm O x α) U.f U.v W‖ * ‖U.ρ‖ ^ (e + 1) ≤ p ^ 12 * ‖S.X.ev W S.t - S.X.ev U.V S.t‖ ^ e) → 0 < e → ∃ F, Row p α y (S.CocycleValueSpan O x) (1 / (e + 1)) c F ∧
    ∀ v c₀ c₁, sy (dd α 1) v = 0 → Z2 O (NodalCurveWithGroup.hm O x α) c₀ c₁ → (∀ i, c₀ (x i) = (v i).coeff 0 ∧ c₁ (x i) = (v i).coeff 1) → ∀ i,
      (sy (F i · 1) v).coeff 1 = α i * jb U (NodalCurveWithGroup.hm O x α) c₀ c₁ 0 ∧ (sy (F i · 1) v).coeff 2 = α i * jb U (NodalCurveWithGroup.hm O x α) c₀ c₁ 1 + α i ^ 2 / 2 * jb U (NodalCurveWithGroup.hm O x α) c₀ c₁ 0
def SmallJetsAtZeros : Prop := ForallNodalCurveLayers fun _ _ _ c _ _ _ _ _ S O x => ∀ n (U : Fin n → S.SheetDatum O) G α η c₀ c₁ (δ : ℝ), NodalCurveWithGroup.HasSimpleZerosInSheets x U G α η → Z2 O (NodalCurveWithGroup.hm O x α) c₀ c₁ → 0 ≤ δ →
  (∀ j i, i ≠ 2 → ‖jb (U j) (NodalCurveWithGroup.hm O x α) c₀ c₁ i‖ ≤ δ) → ∃ μ, ∀ a ∈ O, ‖c₀ a - μ * NodalCurveWithGroup.hm O x α a‖ ≤ c / η * δ
def W0 : Prop := PadicExponential ∧ SenTheoryCharts.Decompletion₂ ∧ TateSenCompletion ∧ TateSenMatrices ∧ OperatorsCanonical ∧ M1 ∧ PlaceValuesAndConjugacy ∧ KummerTowerGroup ∧ MaximumPrinciple₂ ∧ SenTheoryCharts.LaurentPolynomialChartBound ∧ CyclotomicTowerNorms ∧ SenTheoryCharts.AbhyankarTameRoots ∧ CompletedChartRingExists ∧ ChartRingLevels ∧ ChartCoverGluing ∧ S1
def ChartReductionImplications : Prop := W0 → ChartReductionStatement ∧ RestrictionSmallCharts ∧ FieldOnChart₂ ∧ H1 ∧ SumOfResidues₃ ∧ (H1 → FX ∧ DL ∧ LevelZeroOnSheet ∧ DivisionStatement) ∧ (FX → LevelZeroOnSheet → ZeroOrderStatement) ∧ (RestrictionSmallCharts → DL → FieldOnChart₂ → FirstAuxiliaryReduction ∧ FieldNaturality) ∧ (FX → LevelZeroOnSheet → CircleLineUnitGenerator) ∧ (RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → LevelZeroOnSheet → CircleLineUnitGenerator → GG) ∧
  (RestrictionSmallCharts → FirstAuxiliaryReduction → FieldNaturality → LevelZeroOnSheet → CornerAnalyticAlongLine) ∧ (ChartReductionStatement → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → FX → CornerIsLogarithmicForm ∧ (SumOfResidues₃ → ReciprocityStatement)) ∧ (FieldNaturality → CornerIsLogarithmicForm → ReciprocityStatement → FV) ∧ (CocyclesWithGivenValues → SecondAuxiliaryReduction) ∧ (CocyclesWithGivenValues → FieldNaturality → CornerIsLogarithmicForm → CornerIsLinearForm) ∧ (CocyclesWithGivenValues → FieldNaturality → GG → CornerUniformBound) ∧ (CornerIsLinearForm → FieldNaturality → CornerIsLogarithmicForm → FV → SecondAuxiliaryReduction → CocycleSpanRankAndBound) ∧
  (CocyclesWithGivenValues → RestrictionSmallCharts → FieldNaturality → GG → CornerAnalyticAlongLine → ReductionRowsStatement) ∧ (ChartReductionStatement → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → FX → LevelZeroOnSheet → DivisionStatement → CornerIsLinearForm → SmallJetsAtZeros) ∧ (CocyclesWithGivenValues → FieldNaturality → CornerIsLinearForm → GG → ZeroOrderStatement → ReductionRowsStatement → R2 ∧ (SmallJetsAtZeros → R1))
end ProPGrothendieck.PadicSimpsonCocycles
