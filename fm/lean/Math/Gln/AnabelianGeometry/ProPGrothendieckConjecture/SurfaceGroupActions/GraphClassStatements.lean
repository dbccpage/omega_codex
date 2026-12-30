import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p h : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]]
def sv (f : PowerSeries ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] := ∑' k, f.coeff k * z ^ k
def standardSymplecticMatrix₃ {R : Type} [CommRing R] : Ix h → Ix h → R := Sum.elim (fun k => Pi.single (.inr k) 1) fun k => -Pi.single (.inl k) 1
def kv {R : Type} [CommRing R] (i j : Ix h) (d : Ix h → R) : Ix h → R := d i • standardSymplecticMatrix₃ j - d j • standardSymplecticMatrix₃ i
def IsExponentialRootPoint (α : Ix h → ℂ_[p]) (n : ℕ) (z : ℂ_[p]) (u : Ix h → ℂ_[p]) : Prop := ‖z‖ ≤ p ^ n ∧ ∀ i, u i ^ p ^ (n + 2) = exp (p ^ (n + 2) * z * α i)
def iv (n : ℕ) (u : Ix h → ℂ_[p]) (E : (Ix h → ℕ) → ℂ_[p]) : ℂ_[p] := (∑ a : Ix h → Fin (p ^ (n + 2)), E (a ·) / ∏ i, u i ^ (a i : ℕ)) / (p ^ (n + 2)) ^ (2 * h)
def IsGermFamilyOf (α : Ix h → ℂ_[p]) (F : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries ℂ_[p]) (φ : (Ix h → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∀ n, (∀ a, ∃ R > (p : ℝ) ^ n, ∃ M, Bd R M (tr p α n a F)) ∧ ∀ z u, IsExponentialRootPoint α n z u → φ u = iv n u fun a => sv (tr p α n a F) z
end
def PowerSeriesValueBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (f : PowerSeries ℂ_[p]) (R M : ℝ), p ≠ 2 → Bd R M f → (∀ (r : ℂ_[p]) N, ‖r‖ < R → (∀ z, ‖z‖ ≤ ‖r‖ → ‖sv f z‖ ≤ N) → Bd ‖r‖ N f) ∧
  ∀ z, ‖z‖ < R → ‖sv f z‖ ≤ M ∧ (∀ g N, Bd R N g → sv (f + g) z = sv f z + sv g z ∧ sv (f * g) z = sv f z * sv g z) ∧ ∀ u, ‖u‖ * R * p ≤ 1 → Bd R 1 (ex u) ∧ sv (ex u) z = exp (z * u)
def GermFamilyStatement : Prop := ∀ (p h : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (α : Ix h → ℂ_[p]) F φ, p ≠ 2 → ‖α‖ ≤ 1 → IsGermFamilyOf α F φ → (∀ n M, (∀ z u, IsExponentialRootPoint α n z u → ‖φ u‖ ≤ M) → GermsBoundedOnDisc p α 1 n M F) ∧
  ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, (∃ M, Bd (p : ℝ)⁻¹ M (F ζ)) ∧ ∀ z, ‖z‖ < (p : ℝ)⁻¹ → sv (F ζ) z = φ fun i => algebraMap _ _ (ζ i) * exp (z * α i)
def CornerRules : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J, ∀ V ∈ X.PP t Bᶜ, (∀ n (ρ ρ' : _ → Matrix (Fin n) (Fin n) ℂ_[p]), (AutomorphismCondition X (fun s => ρ s = ρ' s) → th X t ρ V = th X t ρ' V) ∧
    (IsUnramifiedContinuousRep X t B J ρ → ∀ s ∈ J, s t = t → th X t ρ (s • V) * ρ s = ρ s * th X t ρ V)) ∧ ∀ ψ c c' : X.Au → ℂ_[p], (IsUnramifiedContinuousRep X t B J (fun s => !![ψ s, c s; 0, 1]) → IsUnramifiedContinuousRep X t B J (fun s => !![ψ s, c' s; 0, 1]) →
    cr X t ψ (ψ - 1) V = th X t (fun s => !![ψ s]) V 0 0 ∧ ∀ a : ℂ_[p], cr X t ψ (a • c + c') V = a * cr X t ψ c V + cr X t ψ c' V) ∧
  (IsUnramifiedContinuousRep X t B J (fun s => !![1, 0, c s; ψ s, 1, c' s; 0, 0, 1]) → ∃ b, th X t (fun s => !![1, 0, c s; ψ s, 1, c' s; 0, 0, 1]) V = !![0, 0, cr X t 1 c V; cr X t 1 ψ V, 0, b; 0, 0, 0]) ∧
  (IsUnramifiedContinuousRep X t B J (fun s => !![1, ψ s, c' s; 0, 1, c s; 0, 0, 1]) → ∃ b, th X t (fun s => !![1, ψ s, c' s; 0, 1, c s; 0, 0, 1]) V = !![0, cr X t 1 ψ V, b; 0, 0, cr X t 1 c V; 0, 0, 0])
def LayerRepresentations : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ _ S O _ => ∀ v (N : OpenNormalSubgroup Q), N.toSubgroup ≤ O → ∃ L : IntermediateField (Qb p) S.X.Ω, S.M v ≤ L ∧ (S.X.PointwiseFixingSubgroup L : Set _) = S.J N.toSubgroup v ∧
  (∀ x, x ∈ L ↔ ∀ s ∈ S.X.PointwiseFixingSubgroup L, s x = x) ∧ (∀ W u, IsPlaceTrivialOnConstants ℚ_[p] W → ¬ S.IsMarkedPlaceAtVertex v W → IsUniformiserIn S.X (S.M v) W u → IsUniformiserIn S.X L W u) ∧ ∀ n (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]) f, ContinuousOn ρ N → ρ 1 = 1 → (∀ a ∈ N, ∀ b ∈ N, ρ (a * b) = ρ a * ρ b) →
    IsUnramifiedContinuousRep S.X S.t S.B (S.X.PointwiseFixingSubgroup L) (fun s => ρ (f * S.π v s * f⁻¹)) ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → ¬ S.IsMarkedPlaceAtVertex v W → ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s • W = W → S.π v s = 1
def KoszulCocycleTraces : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h _ O x => ∀ (α : Ix h → ℂ_[p]) i j, ‖α‖ ≤ 1 → ∃ c : Q → (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries ℂ_[p], ∀ n, ∃ N : OpenNormalSubgroup Q, N.toSubgroup ≤ O ∧
  (∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), ∀ k, ContinuousOn (fun γ => (c γ ζ).coeff k) N) ∧ ∀ γ ∈ N, ‖NodalCurveWithGroup.hm O x α γ‖ * p ^ (n + 2) ≤ 1 ∧ (∀ a, Bd (p ^ (n + 1)) 1 (tr p α n a (c γ))) ∧
    (∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), ∀ γ' ∈ N, c (γ * γ') ζ = c γ ζ + ex (NodalCurveWithGroup.hm O x α γ) * c γ' ζ) ∧ ∀ z ψ c', IsExponentialRootPoint α n z (ψ ∘ x) → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → c' ∘ x = kv i j (ψ ∘ x - 1) →
      ψ γ = exp (z * NodalCurveWithGroup.hm O x α γ) ∧ c' γ = iv n (ψ ∘ x) fun a => sv (tr p α n a (c γ)) z
def GermFamilyExists : Prop := ForallNodalCurveLayers fun p _ _ _ _ _ _ _ h S O x => ∀ (α : Ix h → ℂ_[p]) i j f v, ‖α‖ ≤ 1 → ∀ V ∈ S.X.PP S.t S.Bᶜ, ∃ F φ, IsGermFamilyOf α F φ ∧
  ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → c ∘ x = kv i j (ψ ∘ x - 1) → φ (ψ ∘ x) = S.cv ψ c f v V
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (t : X.Ω) (B : Set (Qb p)) (J : Subgroup X.Au) (l c c' : X.Au → ℂ_[p]) (G : X.Ω)
def b3 (i : Fin 3) (V : X.ValuationRings) : ℂ_[p] := th X t (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) V i 2
def H3 : Prop := IsUnramifiedContinuousRep X t B J (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) ∧ J ≤ X.PointwiseFixingSubgroup {t} ∧ B.Nonempty ∧ (∀ s ∈ J, ‖l s‖ ≤ 1) ∧ G ≠ 0 ∧ ChartFunctionCondition t B J G ∧ ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = X.ev V G
def IsSimpleZeroWithSmallJets (η δ : ℝ) (V : X.ValuationRings) (ρ : Qb p) (b : X.Ω) : Prop := IsSheetOverDisc X t B J V ρ b ∧ X.ev V G = 0 ∧ (∀ W ∈ SheetPlacesOverDisc X t V ρ b, η * ‖X.ev W t - X.ev V t‖ ≤ ‖ρ‖ ^ 2 * ‖X.ev W G‖) ∧ ∀ i, i ≠ 2 → ‖ρ * b3 t l c c' i V‖ ≤ δ
def PoleOrUnramifiedAt (W : X.ValuationRings) : Prop := ∀ w w', IsParameterWithDlog t B W w w' → X.ev W (w' * G) ≠ 0 ∨ (IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W (w' * G) ∧ ∀ s ∈ J, s • W = W → c s = 0 ∧ c' s = 0)
def nv (s : X.Au) : Fin 3 → ℂ_[p] := ![c s / l s, c' s / l s - c s / 2, 0]
end
def B1 : Prop := ForAllCharts₂ fun p _ X k => ∀ (M : CompletedChartRing k) t B J l c c' G η δ V ρ b ε (z : Qb p), H3 t B J l c c' G → 0 < η → IsSimpleZeroWithSmallJets t B J l c c' G η δ V ρ b → k.g = Polynomial.X → t = X.c z + X.c ρ * k.τ 0 → V ∈ k.Y →
  ChartRingElementCondition t B J k M V ρ b ε → ∀ i, i ≠ 2 → ∃ a : M.A, ∀ W : k.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → ‖b3 t l c c' i W / X.ev W G - M.e W a‖ * ‖X.ev W t - X.ev V t‖ ≤ p ^ 6 * δ / η * ‖ρ‖
def B2 : Prop := ForAllCharts₂ fun _ _ X k => ∀ (M : CompletedChartRing k) t B J l c c' G a (ε : M.A), H3 t B J l c c' G → IsNearestPoint t B k a → k.Y0 ⊆ X.PP t Bᶜ → ε * ε = ε → (∀ s : k.G, s.1 ∈ J → s • ε = ε) →
  (∀ W ∈ k.Y, PoleOrUnramifiedAt t B J c c' G W) → (∀ W : k.Y, W.1 ∈ k.Y0 → X.ev W G = 0 → M.e W ε = 0 ∧ W.1.valuation G = W.1.valuation (t - X.c (X.ev W t))) →
  ∀ i, i ≠ 2 → ∃ g : M.A, ∀ W : k.Y, M.e W ε = 1 → (W.1 ∈ k.Y0 → M.e W g = b3 t l c c' i W / X.ev W G) ∧ ∀ s ∈ J, s • W.1 = W.1 → l s ≠ 0 → M.e W g = nv l c c' s i
def B3 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J l c c' G η δ n (V : Fin n → X.ValuationRings) (ρ : Fin n → Qb p) (b : Fin n → X.Ω), H3 t B J l c c' G → 0 < η → 0 < δ → (∀ j, IsSimpleZeroWithSmallJets t B J l c c' G η δ (V j) (ρ j) (b j)) →
  Pairwise (fun j m => Disjoint (SheetPlacesOverDisc X t (V j) (ρ j) (b j)) (SheetPlacesOverDisc X t (V m) (ρ m) (b m))) → (∀ W, PoleOrUnramifiedAt t B J c c' G W) → (∀ W ∈ X.PP t Bᶜ, X.ev W G = 0 → ∃ j, ∃ s ∈ J, s • W = V j) →
  ∀ i, i ≠ 2 → ∃ μ, (∀ W ∈ X.PP t Bᶜ, (∀ j, ‖ρ j‖ < ‖X.ev W t - X.ev (V j) t‖) → ‖b3 t l c c' i W / X.ev W G - μ‖ ≤ p ^ 6 * δ / η) ∧
    ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → ∀ s ∈ J, s • W = W → l s ≠ 0 → ‖nv l c c' s i - μ‖ ≤ p ^ 6 * δ / η
def ForAllCurvesWithBoundaryPlaces (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → IntermediateField (Qb p) X.Ω → ℕ → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ t B (M : IntermediateField (Qb p) X.Ω) g, t ∈ M → B.Nonempty → IsFunctionFieldOfGenus (Qb p) M g → IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (n := 0) 1 → T p X t B M g
def AreBoundaryPlaceRepresentatives {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (t : X.Ω) (B : Set (Qb p)) (M : Set X.Ω) {n : ℕ} (V : Fin n → X.ValuationRings) : Prop :=
  (∀ i, ∃ w w', IsParameterWithDlog t B (V i) w w') ∧ ∀ W w w', IsParameterWithDlog t B W w w' → ∃! i, ∃ g ∈ X.PointwiseFixingSubgroup M, g • V i = W
def BoundaryPlaceGenerators : Prop := ForAllCurvesWithBoundaryPlaces fun p _ X t B M g => ∃ (n : ℕ) (V : Fin n → X.ValuationRings) (s : Fin n → X.Au) (x : Ix g → X.Au), AreBoundaryPlaceRepresentatives t B M V ∧ (∀ i, IsCanonicalInertiaGenerator X M (V i) (s i)) ∧ (∀ i, x i ∈ X.PointwiseFixingSubgroup M) ∧
  (∀ (α : Ix g → ℂ_[p]) (r : Fin n → ℂ_[p]), ∑ i, r i = 0 → ∃ l, IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s; 0, 1]) ∧ l ∘ x = α ∧ l ∘ s = r) ∧ ∀ l' : X.Au → ℂ_[p], IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l' s; 0, 1]) →
    ∑ i, l' (s i) = 0 ∧ (∀ a ∈ X.PointwiseFixingSubgroup M, ‖l' a‖ ≤ max ‖l' ∘ x‖ ‖l' ∘ s‖) ∧ ∀ l, IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s; 0, 1]) → l ∘ s = 0 →
      ∃ c : X.Au → ℂ_[p], IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s, c s; 0, 1, l' s; 0, 0, 1]) ∧ ∑ i, c (s i) + sy (l ∘ x) (l' ∘ x) = 0
def LogarithmicFormsExist : Prop := ForAllCurvesWithBoundaryPlaces fun p _ X t B M g => ∀ n (V : Fin n → X.ValuationRings), AreBoundaryPlaceRepresentatives t B M V → ∃ G : Fin (g + n - 1) → X.Ω, (∀ i, ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) (G i)) ∧ ∀ f, ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) f → f ∈ Submodule.span (Qb p) (Set.range G)
def IsotropicSubspaceStatement : Prop := ∀ (C : Type) [NormedField C] [IsUltrametricDist C] (g : ℕ) (K : Submodule C (Ix g → C)), (∀ a ∈ K, ∀ b ∈ K, sy a b = 0) → Module.finrank C K ≤ g ∧
  (Module.finrank C K = g → ∀ w (η : ℝ), (∀ a ∈ K, ‖a‖ ≤ 1 → ‖sy a w‖ ≤ η) → ∃ a ∈ K, ‖w - a‖ ≤ η)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (O : Subgroup Q)
def AreVertexRepresentatives {n : ℕ} (f : Fin n → Q) (v : Fin n → Fin (S.r + 1)) : Prop := ∀ f' v', ∃! i, v i = v' ∧ ∃ o ∈ O, ∃ a ∈ S.X.PointwiseFixingSubgroup (S.M v'), f' = o * f i * S.π v' a
def AreEdgeRepresentatives {m : ℕ} (f : Fin m → Q) (e : Fin m → Fin S.k) : Prop := ∀ f' e', ∃! i, e i = e' ∧ ∃ o ∈ O, ∃ a, f' = o * f i * S.y (e', true) a
end
def LayerGenusFormula₂ : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h S O _ => ∃ (n m : ℕ) (f : Fin n → Q) (v : _) (f' : Fin m → Q) (e : _) (γ : _ → ℕ) (L : _ → IntermediateField (Qb p) S.X.Ω), AreVertexRepresentatives S O f v ∧ AreEdgeRepresentatives S O f' e ∧
  (∀ v, (S.X.PointwiseFixingSubgroup (L v) : Set _) = S.J O v ∧ IsFunctionFieldOfGenus (Qb p) (L v) (γ v)) ∧ ∑ i, γ (v i) + m + 1 = h + n
def GraphClassSubspace : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h S O x => ∀ n m (f : Fin n → Q) v (f' : Fin m → Q) e, AreVertexRepresentatives S O f v → AreEdgeRepresentatives S O f' e → ∃ K : Submodule ℂ_[p] (Ix h → ℂ_[p]),
  (∀ α, α ∈ K ↔ ∀ f v, ∀ s ∈ S.J O v, NodalCurveWithGroup.hm O x α (f * S.π v s * f⁻¹) = 0) ∧ Module.finrank ℂ_[p] K + n = m + 1
def OfQ : Prop := W0 → PowerSeriesValueBounds ∧ LayerRepresentations ∧ BoundaryPlaceGenerators ∧ LogarithmicFormsExist ∧ IsotropicSubspaceStatement ∧ (PowerSeriesValueBounds → GermFamilyStatement) ∧ (FieldNaturality → CornerRules) ∧ (PowerSeriesValueBounds → CocyclesWithGivenValues → KoszulCocycleTraces) ∧ (PowerSeriesValueBounds → CocyclesWithGivenValues → KoszulCocycleTraces → LayerRepresentations → CornerRules → CornerAnalyticAlongLine → GermFamilyExists) ∧ (PowerSeriesValueBounds → CocyclesWithGivenValues → LayerRepresentations → CornerRules → RestrictionSmallCharts → FieldNaturality → GG → CornerAnalyticAlongLine → GermFamilyStatement → GermFamilyExists → ReductionRowsStatement) ∧
  (RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerRules → FX → LevelZeroOnSheet → B1) ∧ (RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerRules → DivisionStatement → B2) ∧ (ChartReductionStatement → RestrictionSmallCharts → LevelZeroOnSheet → B1 → B2 → B3) ∧ (CocyclesWithGivenValues → LayerRepresentations → FieldNaturality → CornerRules → CornerIsLogarithmicForm → B3 → SmallJetsAtZeros) ∧ (CornerRules → CornerIsLogarithmicForm → ReciprocityStatement → BoundaryPlaceGenerators → LogarithmicFormsExist → IsotropicSubspaceStatement → FV) ∧ (LayerRepresentations → LayerGenusFormula₂) ∧ (CocyclesWithGivenValues → GraphClassSubspace)
end ProPGrothendieck.PadicSimpsonCocycles
