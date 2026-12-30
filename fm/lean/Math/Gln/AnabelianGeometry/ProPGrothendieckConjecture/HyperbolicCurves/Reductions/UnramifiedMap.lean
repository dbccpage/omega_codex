import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) (J : Subgroup X.Au) {Q : Type} [Group Q] [TopologicalSpace Q] (π : X.Au → Q) (O : Subgroup Q) {h : ℕ}
structure IsUnramifiedContinuousMap : Prop where
  rc : IsUnramifiedContinuousRep X t B J (n := 0) 1
  ft : J ≤ X.PointwiseFixingSubgroup {t}
  ne : B.Nonempty
  mul : ∀ s ∈ J, ∀ s' ∈ J, π (s * s') = π s * π s'
  con : ∀ N : OpenSubgroup Q, AutomorphismCondition X (π · ∈ N)
  ur : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ J, s • V = V → π s = 1
def CocycleForm (ψ c : Q → ℂ_[p]) (V : X.PP t Bᶜ) : ℂ_[p] := cr X t (ψ ∘ π) (c ∘ π) V
def CocycleValueSpan₂ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (x : Ix h → Q) (ζ : Ix h → SeriesGrowthTranscendence.Ab) : Submodule ℂ_[p] (Ix h → ℂ_[p]) :=
  Submodule.span _ {w | ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = algebraMap SeriesGrowthTranscendence.Ab _ ∘ ζ ∧ c ∘ x = w ∧ CocycleForm X t B π ψ c = 0}
def KillsConjugatePowers {n : ℕ} (y : Fin n → Q) (l : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ∀ i u (k : ℕ), u * y i ^ k * u⁻¹ ∈ O → l (u * y i ^ k * u⁻¹) = 0
def R3 {n : ℕ} (y : Fin n → Q) : Prop := ∃ (O : OpenNormalSubgroup Q) (l : Fin 3 → Q → ℂ_[p]), (∀ i, KillsConjugatePowers O.toSubgroup y (l i)) ∧ LinearIndependent ℂ_[p] fun i => CocycleForm X t B π 1 (l i)
variable {X} in
def InducesGroupMap {X' : ClosedCurveField p} {M : IntermediateField (Qb p) X'.Ω} (θ : X'.Ω ≃ₐ[Qb p] X.Ω) (k : ProPGrothendieck.Ge M →* Q) : Prop := ∀ s ∈ J, ∃ u : ProPGrothendieck.Ge M, (∀ x, s (θ x) = θ (u.1 x)) ∧ k u = π s
def F0 (l : X.Au → ℂ_[p]) : Prop := ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, AutomorphismCondition X fun g => l (s * g * s⁻¹) = X.res s • l g
def IsSumOfFunctionValues (b : X.PP t Bᶜ → ℂ_[p]) : Prop := ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → X.Ω), ∀ V : X.PP t Bᶜ, (∀ i, G i ∈ V.1) ∧ b V = ∑ i, a i * X.ev V (G i)
def InfinitelyManyParameterValues (R : X.PP t Bᶜ → Prop) : Prop := {z | ∃ V, R V ∧ X.ev V t = z}.Infinite
variable {X} in
def jt {n : ℕ} (D : Derivation (Qb p) X.Ω X.Ω) (G : Fin n → X.Ω) (a : Fin n → ℂ_[p]) (V : X.ValuationRings) (e : ℕ) : ℂ_[p] := ∑ i, a i * X.ev V (D^[e] (G i))
def IsFormMatrix {n : ℕ} (x : Ix h → Q) (G : Fin n → X.Ω) (A : Matrix (Fin n) (Ix h) ℂ_[p]) : Prop := LinearIndependent (Qb p) G ∧ (∀ i, ChartFunctionCondition t B J (G i)) ∧
  ∀ α V, CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x α) V = ∑ i, (A *ᵥ α) i * X.ev V (G i)
def MapsKernelsToKernels {g : ℕ} (S : NodalCurveWithGroup p Q g) : Prop := ∀ (O : OpenNormalSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 l f v V = 0) → CocycleForm X t B π 1 l = 0
end
def ForAllMapsToProfinite (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (_ : X.Ω) (_ : Set (Qb p)) (_ : Subgroup X.Au) (Q : Type) [Group Q] [TopologicalSpace Q], (X.Au → Q) → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ t B J (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] π, IsUnramifiedContinuousMap X t B J π → T p X t B J Q π
def ForAllMapsToSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (X : ClosedCurveField p) (_ : X.Ω) (_ : Set (Qb p)) (_ : Subgroup X.Au) (Y : ClosedProPSurfaceGroup p), NodalCurveWithGroup p Y.Q Y.g → (X.Au → Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] X t B J Y S π, IsUnramifiedContinuousMap X t B J π → T p X t B J Y S π
def ForAllMapsToLayers (T : ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (X : ClosedCurveField p) (_ : X.Ω) (_ : Set (Qb p)) (_ : Subgroup X.Au) (Y : ClosedProPSurfaceGroup p), (X.Au → Y.Q) → Subgroup Y.Q → ∀ h : ℕ, (Ix h → Y.Q) → Prop) : Prop :=
  ForAllMapsToSurfaceGroups fun p _ _ X t B J Y _ π => ∀ (O : OpenNormalSubgroup Y.Q) h x, Y.IsSurfaceSystemOf O.toSubgroup x → (∀ s ∈ J, π s ∈ O) → T p X t B J Y π O.toSubgroup h x
def RestrictionCompositionFormRules : Prop := ForAllMapsToProfinite fun p _ X t B J Q _ _ π => ∀ O : OpenSubgroup Q, (∃ J' : Subgroup X.Au, (∀ s, s ∈ J' ↔ s ∈ J ∧ π s ∈ O) ∧
    (∀ n (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]), ContinuousOn ρ O → ρ 1 = 1 → (∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) → IsUnramifiedContinuousRep X t B J' (ρ ∘ π)) ∧
    ∀ (R : Type) [Group R] [TopologicalSpace R] (q : Q → R), ContinuousOn q O → (∀ a ∈ O, ∀ b ∈ O, q (a * b) = q a * q b) → IsUnramifiedContinuousMap X t B J' (q ∘ π)) ∧
  ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ ψ' c', Set.EqOn ψ ψ' O → Set.EqOn c c' O → CocycleForm X t B π ψ c = CocycleForm X t B π ψ' c') ∧
    (∀ (a : ℂ_[p]) c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c' → CocycleForm X t B π ψ (a • c + c') = a • CocycleForm X t B π ψ c + CocycleForm X t B π ψ c') ∧ (ψ = 1 → IsSumOfFunctionValues X t B (CocycleForm X t B π 1 c)) ∧
    ∀ s ∈ J, ∀ V W : X.PP t Bᶜ, W.1 = s • V.1 → CocycleForm X t B π (fun u => ψ ((π s)⁻¹ * u * π s)) (fun u => c ((π s)⁻¹ * u * π s)) W = CocycleForm X t B π ψ c V
def InfiniteZerosVanishing : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)), Transcendental (Qb p) t → B.Finite → (∀ b, IsSumOfFunctionValues X t B b → InfinitelyManyParameterValues X t B (b · = 0) → b = 0) ∧ InfinitelyManyParameterValues X t B (fun _ => True) ∧ ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V ∈ X.PP t Bᶜ
def ExistsFormMatrix : Prop := ForAllMapsToLayers fun _ _ _ X t B J _ π O _ x => ∃ (n : ℕ) (G : Fin n → X.Ω) (A : _), IsFormMatrix X t B J π O x G A
def OrderOfZeroOfForms : Prop := ForAllMapsToProfinite fun p _ X t B J _ _ _ _ => ∀ n (G : Fin n → X.Ω) a (D : Derivation (Qb p) X.Ω X.Ω) (e : ℕ), D t = 1 → (∀ i, ChartFunctionCondition t B J (G i)) → ∀ V ∈ X.PP t Bᶜ, (∀ j < e, jt D G a V j = 0) →
  ∃ ρ b, IsSheetOverDisc X t B J V ρ b ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖jt D G a W 0‖ * ‖ρ‖ ^ (e + 1) ≤ ‖X.ev W t - X.ev V t‖ ^ e
def PullbackFamilyExists : Prop := ForAllMapsToLayers fun p _ _ X t B _ _ π O h x => ∀ (α : Ix h → ℂ_[p]) i j V, ‖α‖ ≤ 1 → ∃ F φ, IsGermFamilyOf α F φ ∧ ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → c ∘ x = kv i j (ψ ∘ x - 1) → φ (ψ ∘ x) = CocycleForm X t B π ψ c V
def UnramifiedMapRows : Prop := ForAllMapsToLayers fun p _ _ X t B J _ π O _ x => ∀ (V : X.PP t Bᶜ) ρ b α y (e : ℕ), IsSheetOverDisc X t B J V ρ b → ‖α‖ ≤ 1 → α ≠ 0 → 0 < e → (∀ β, sy y β = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x β) V) →
  (∀ W : X.PP t Bᶜ, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ‖CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x α) W‖ * ‖ρ‖ ^ (e + 1) ≤ ‖X.ev W t - X.ev V t‖ ^ e) → ∃ c F, Row p α y (CocycleValueSpan₂ X t B π O x) (1 / (e + 1)) c F
def RowVanishingOffWalls : Prop := ∀ (p h s : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (α y : Ix h → ℂ_[p]) Φ (θ c : ℝ) F (n : Fin s → Ix h → ℤ_[p]), p ≠ 2 → ‖α‖ ≤ 1 → θ < 1 → Row p α y Φ θ c F → (∀ j, ∑ i, zC p (n j i) * α i ≠ 0) →
  (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, (∀ j, ∏ i, ζ i ^ (n j i).appr m ≠ 1) → ∀ v, sy (fun i => algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ i) - 1) v = 0 → v ∈ Φ ζ) → AreParallel α y
def LayerElementsStatement : Prop := ForAllMapsToLayers fun p _ _ X t B _ Y π O _ _ => ∀ s (q : Fin s → Y.Q), (∀ j, q j ∈ O ∧ ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l ∧ l (q j) ≠ 0) →
  (∀ ψ c m, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, ψ u ^ p ^ m = 1) → (∀ j, ψ (q j) ≠ 1) → CocycleForm X t B π ψ c = 0) → ∀ V, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → CocycleForm X t B π 1 l V = 0) ∨ ∃ j, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (CocycleForm X t B π 1 l V = 0 ↔ l (q j) = 0)
def ElementsSeenByOpenHoms : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (a b : Y.Q), (a ≠ 1 → ∃ (O : OpenSubgroup Y.Q) (l : _), a ∈ O ∧ NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l ∧ l a ≠ 0) ∧
  (a * b ≠ b * a → ∃ (O : OpenSubgroup Y.Q) (l m : _), a ∈ O ∧ b ∈ O ∧ NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O.toSubgroup 1 l ∧ NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m ∧ l a * m b ≠ l b * m a)
def D1 : Prop := ForAllMapsToProfinite fun p _ X t B J Q _ _ π => ∀ n (y : Fin n → Q), ¬ R3 X t B π y → ∃ N : OpenSubgroup Q, ∀ O : OpenNormalSubgroup Q, O.toOpenSubgroup ≤ N → ∀ ψ c m, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ u ∈ O, ψ u ^ p ^ m = 1) →
  (∃ s ∈ J, π s ∈ O ∧ ψ (π s) ≠ 1) → (∀ i u, ∃ k : ℕ, u * y i ^ k * u⁻¹ ∈ O ∧ ψ (u * y i ^ k * u⁻¹) ≠ 1) → CocycleForm X t B π ψ c = 0
def DD : Prop := ForAllMapsToSurfaceGroups fun _ _ _ X t B J Y _ π => ∀ n (y : Fin n → Y.Q), (∀ i, y i ≠ 1) → (∃ s ∈ J, ∃ s' ∈ J, π s * π s' ≠ π s' * π s) →
  (∃ (O : OpenSubgroup Y.Q) (l : _), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ CocycleForm X t B π 1 l ≠ 0) → R3 X t B π y
def GenericPointsLieOnCurves : Prop := SeriesGrowthTranscendence.AV fun p h D _ _ _ => ∀ (C : Type) [NormedField C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C] (e : C →ₐ[SeriesGrowthTranscendence.Ab] D) (Φ : _ → Submodule C _) Ψ s (c : AffineCurveWithVectorField C h) (c' : Fin s → AffineCurveWithVectorField D h) N (𝓕 : Set (MvPolynomial (Ix h) D)),
  (∀ x, ‖e x‖ = ‖x‖) → Uncountable C → Sat D → CurvesCarryingRows p Ψ c' N → (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, Ψ ζ ≤ Submodule.span D ((e ∘ ·) '' Φ ζ)) → 𝓕.Countable →
  (∀ f ∈ 𝓕, (∃ d, f.IsHomogeneous d) ∧ ∀ y ∈ NodalCurveReduction.FormZeroSet c', MvPolynomial.eval y f = 0) → ∃ A : Set C, A.Countable ∧ ∀ z : _ → C, z 0 ∉ A → c.LiesOnAffineCurve z → c.IsSmoothCurvePoint z → c.JetsLinearIndependent z →
    (∀ α, ‖α‖ ≤ 1 → α ≠ 0 → c.IsTangentHyperplane z α → ∃ b, HasDoubleZeroRow p α (c.jt z 0) Φ b) → ∀ f ∈ 𝓕, MvPolynomial.eval (e ∘ c.jt z 0) f = 0
def TargetOverLimitField : Prop := SurfaceActionLimitTower.J.ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g h r x => ∀ (S : NodalCurveWithGroup p Q g) F, Dim p (S.CocycleValueSpan r.ker x) → IsPulledBackChowForm S r x F → ∃ (D : Type) (_ : NormedField D) (_ : IsUltrametricDist D) (_ : CharZero D) (_ : Algebra SeriesGrowthTranscendence.Ab D)
  (e : ℂ_[p] →ₐ[SeriesGrowthTranscendence.Ab] D) (Ψ : _) (s : ℕ) (c : Fin s → AffineCurveWithVectorField D h) (N : _), (∀ x, ‖e x‖ = ‖x‖) ∧ Sat D ∧ CurvesCarryingRows p Ψ c N ∧ (∀ ζ, Ψ ζ ≤ Submodule.span D ((e ∘ ·) '' S.CocycleValueSpan r.ker x ζ)) ∧ NodalCurveReduction.FormVanishesOn (F.map (e : ℂ_[p] →+* D)) (NodalCurveReduction.FormZeroSet c)
def CountableConstantsSpecialise : Prop := ∀ (k C : Type) [Field k] [IsAlgClosed k] [Uncountable k] [Field C] [Algebra k C] (A : Set C), A.Countable → Nonempty (Algebra.adjoin k A →ₐ[k] k)
def CountableFamilySpecialisation : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B (I : Type) [Countable I] (b : I → X.PP t Bᶜ → ℂ_[p]) (f₀ : MvPolynomial (I × X.PP t Bᶜ) (Qb p)), (∀ j, IsSumOfFunctionValues X t B (b j)) → MvPolynomial.aeval b.uncurry f₀ ≠ 0 →
  ∃ g : I → X.Ω, (∀ j, ∀ V ∈ X.PP t Bᶜ, g j ∈ V) ∧ MvPolynomial.eval (fun u => X.ev u.2 (g u.1)) f₀ ≠ 0 ∧
    ∀ f : MvPolynomial (I × X.PP t Bᶜ) (Qb p), MvPolynomial.aeval b.uncurry f = 0 → MvPolynomial.eval (fun u => X.ev u.2 (g u.1)) f = 0
def AffineModelOfSource : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)) h n (G : Fin n → X.Ω) (A : Matrix (Fin n) (Ix h) ℂ_[p]) (D : Derivation (Qb p) X.Ω X.Ω), B.Finite → D t = 1 → LinearIndependent (Qb p) G → 3 ≤ A.rank →
  ∃ c : AffineCurveWithVectorField ℂ_[p] h, ∀ E : Set ℂ_[p], E.Countable → InfinitelyManyParameterValues X t B fun V => ∃ z : _ → ℂ_[p], z 0 ∉ E ∧ c.LiesOnAffineCurve z ∧ c.IsSmoothCurvePoint z ∧ c.JetsLinearIndependent z ∧ ∀ e α, sy (c.jt z e) α = jt D G (A *ᵥ α) V e
def SourcePointsOnTargetCurve : Prop := ForAllMapsToSurfaceGroups fun p _ _ X t B _ Y S π => ∀ (G : Type) [Group G] [Fintype G] h (r : Y.Q →* G) (x : Ix h → Y.Q) F (α : Fin 3 → _), IsDeepLayerWithGenerators p Y.g r x → Dim p (S.CocycleValueSpan r.ker x) → IsPulledBackChowForm S r x F → MapsKernelsToKernels X t B π S →
  LinearIndependent ℂ_[p] (fun i => CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x (α i))) → InfinitelyManyParameterValues X t B fun V => ∀ a b, CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x a) V = 0 → CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x b) V = 0 → NodalCurveReduction.e2 F a b = 0
def IsNonconstantMapToCurve {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) {h : ℕ} (F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)) (g : Fin h → X.Ω) : Prop :=
  2 ≤ Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g)) ∧ InfinitelyManyParameterValues X t B fun V => (∀ i, g i ∈ V.1) ∧ (fun i => X.ev V (g i)) ∈ C.FormCurvePoints F
def FormMapOverConstants : Prop := ForAllMapsToSurfaceGroups fun p _ _ X t B J Y S π => ∀ (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)] (r : ∀ l, Y.Q →* G l) (h : ℕ → ℕ) (x : ∀ l, Ix (h l) → Y.Q) (ω : ∀ l, Fin (h l) → _) (ρ : ∀ l, G l →* _) (F : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)),
  S.k = 0 → IsFrattiniSeries p Y.g r x → (∀ l, Dim p (S.CocycleValueSpan (r l).ker (x l)) ∧ IsLayerChowData (h := h l) S (r l) (ω l) (ρ l) (F l)) → MapsKernelsToKernels X t B π S → R3 X t B π (Fin.elim0 : Fin 0 → Y.Q) →
  ∃ β : S.X.Ω →ₗ[Qb p] X.Ω, (∀ l i, ∀ s ∈ J, s (β (ω l i 1 0)) = ∑ j, ρ l (r l (π s)) j i • β (ω l j 1 0)) ∧ ∀ᶠ l in atTop, IsNonconstantMapToCurve X t B (F l) fun i => β (ω l i 1 0)
def I3 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (G : Type) [Group G] [Fintype G] (r : Y.Q →* G) h (ω : Fin h → T.KK) ρ F g, Transcendental (Qb p) t → C.IsLinearSystemWithForm T r ω ρ F → IsNonconstantMapToCurve X t B F g →
  LinearIndependent (Qb p) g ∧ ∃ θ : C.rt T ω →ₐ[Qb p] X.Ω, ∀ (a b : Fin h → Qb p) (z : C.rt T ω), z.1 = (∑ i, a i • ω i) / ∑ i, b i • ω i → θ z = (∑ i, a i • g i) / ∑ i, b i • g i
def CompleteTargetForStructures : Prop := ForAllMapsToSurfaceGroups fun p _ _ X t B J Y S π => S.k = 0 → (∀ O h (x : Ix h → _), Y.IsSurfaceSystemOf O x → Dim p (S.CocycleValueSpan O x)) → MapsKernelsToKernels X t B π S → R3 X t B π (Fin.elim0 : Fin 0 → Y.Q) →
  ∃ θ : S.X.Ω ≃ₐ[Qb p] X.Ω, ∀ s ∈ J, ∃ s' ∈ S.X.PointwiseFixingSubgroup (S.M 0), (∀ z, s (θ z) = θ (s' z)) ∧ S.π 0 s' = π s
def F1 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J (l : X.Au → ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → F0 X l → ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = 0
def F2 : Prop := PadicSimpsonCocycles.ForAllCurvesWithBoundaryPlaces fun p _ X t B M g => 2 ≤ g → ∃ e : Fin g → X.Au → ℂ_[p], LinearIndependent ℂ_[p] (fun i (s : X.PointwiseFixingSubgroup M) => e i s) ∧ ∀ i, IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, e i s; 0, 1]) ∧ F0 X (e i)
def F3 : Prop := ForAllClosedCurveFields fun p _ X => ∀ t B J (l : X.Au → ℂ_[p]), IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) → J ≤ X.PointwiseFixingSubgroup {t} → B.Nonempty → (∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = 0) →
  ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (e : Fin n → X.Au → ℂ_[p]), (∀ i, IsUnramifiedContinuousRep X t B J (fun s => !![1, e i s; 0, 1]) ∧ F0 X (e i) ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ J, s • V = V → e i s = 0) ∧ ∀ s ∈ J, l s = ∑ i, a i * e i s
def FZ : Prop := ForAllMapsToProfinite fun p _ X t B J Q _ _ π => ∀ (X' : ClosedCurveField p) (M : IntermediateField (Qb p) X'.Ω) C (k : ProPGrothendieck.Ge M →* Q) θ, IsProPCurveGroup p C k → InducesGroupMap J π θ k →
  ∀ (O : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → ((fun u : O.toSubgroup => l u) ∈ HodgeTateWeightZeroPart p k O.toSubgroup ↔ CocycleForm X t B π 1 l = 0)
def ForAllCurvesWithGroups (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (M : IntermediateField (Qb p) X.Ω) (Q : Type) [Group Q] [TopologicalSpace Q], (ProPGrothendieck.Ge M →* Q) → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ M C (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] k, IsProPCurveGroup p C k → T p X M Q k
def ExistsUnramifiedContinuousMap : Prop := ForAllCurvesWithGroups fun _ _ X M Q _ _ k => CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ ∃ t B π, IsUnramifiedContinuousMap X t B (X.PointwiseFixingSubgroup M) π ∧ InducesGroupMap (X.PointwiseFixingSubgroup M) π .refl k
def RetractOfSurfaceGroup : Prop := ForAllCurvesWithGroups fun p _ _ _ Q _ _ _ => (∃ a b : Q, a * b ≠ b * a) → ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (ι : Q →* Y.Q) (ρ : Y.Q →* Q), Continuous ι ∧ Continuous ρ ∧ ∀ a, ρ (ι a) = a
def IsCompletedLevel {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {Q R : Type} [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] (k : ProPGrothendieck.Ge M →* Q) (V : Subgroup Q) (k' : ProPGrothendieck.Ge L →* R) (q : Q → R) : Prop :=
  M ≤ L ∧ IsCompleteCurveProPGroup p k' ∧ ContinuousOn q V ∧ ∀ u : ProPGrothendieck.Ge M, (k u ∈ V ↔ ∀ z ∈ L, u.1 z = z) ∧ ∀ u' : ProPGrothendieck.Ge L, (∀ z, u'.1 z = u.1 z) → k' u' = q (k u)
def LF : Prop := ForAllCurvesWithGroups fun p _ X _ Q _ _ k => (∃ a b : Q, a * b ≠ b * a) → ∃ (n : ℕ) (y : Fin n → Q), (∀ i, y i ≠ 1) ∧ ∀ N : OpenSubgroup Q, ∃ (V : OpenNormalSubgroup Q) (L : IntermediateField (Qb p) X.Ω) (Y : ClosedProPSurfaceGroup p)
  (k' : ProPGrothendieck.Ge L →* Y.Q) (q : Q → Y.Q), V.toOpenSubgroup ≤ N ∧ IsCompletedLevel k V.toSubgroup k' q ∧ ∀ l, KillsConjugatePowers V.toSubgroup y l → ∃ l', NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l' ∧ ∀ v ∈ V, l v = l' (q v)
def CompleteTargetCase : Prop := GeometricIsomorphismCriterion.A1 fun _ _ Y _ _ k => (∃ l : Y.Q → _, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ (fun u : (⊤ : Subgroup Y.Q) => l u) ∉ HodgeTateWeightZeroPart _ k ⊤) ∧ ∀ X t B J π, IsUnramifiedContinuousMap X t B J π →
  (∀ (O : OpenSubgroup Y.Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (fun u : O.toSubgroup => l u) ∈ HodgeTateWeightZeroPart _ k O.toSubgroup → CocycleForm X t B π 1 l = 0) → R3 X t B π (Fin.elim0 : Fin 0 → Y.Q) → ∃ θ, InducesGroupMap J π θ k
def InducingIsomorphismUnique : Prop := GeometricIsomorphismCriterion.A1 fun _ _ _ _ _ k => ∀ (X : ClosedCurveField _) (J : Subgroup X.Au) π θ θ', AutomorphismCondition X (· ∈ J) → InducesGroupMap J π θ k → InducesGroupMap J π θ' k → ∀ z, (∀ u ∈ k.ker, u.1 z = z) → θ z = θ' z
def LevelCompatibility : Prop := ForAllCurvesWithGroups fun p _ X' M Q _ _ k => (∃ a b : Q, a * b ≠ b * a) → ∀ X t B J π, IsUnramifiedContinuousMap X t B J π → (∀ θ θ', InducesGroupMap J π θ k → InducesGroupMap J π θ' k → ∀ z ∈ M, θ z = θ' z) ∧
  ∀ N : OpenSubgroup Q, (∀ (V : OpenNormalSubgroup Q) (L : IntermediateField (Qb p) X'.Ω) (Y : ClosedProPSurfaceGroup p) (k' : ProPGrothendieck.Ge L →* Y.Q) q (J' : Subgroup X.Au), V.toOpenSubgroup ≤ N → IsCompletedLevel k V.toSubgroup k' q →
    (∀ s, s ∈ J' ↔ s ∈ J ∧ π s ∈ V) → ∃ θ, InducesGroupMap J' (q ∘ π) θ k') → ∃ θ, InducesGroupMap J π θ k
def MM : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (X : ClosedCurveField p) (t : _) (B : _) (J : _) (Y : ClosedProPSurfaceGroup p) (S : NodalCurveWithGroup p Y.Q Y.g) (π : _), IsUnramifiedContinuousMap X t B J π ∧ S.k = 0 ∧ MapsKernelsToKernels X t B π S ∧ R3 X t B π (Fin.elim0 : Fin 0 → Y.Q)
def OfH : Prop := (RestrictionCompositionFormRules → ExistsFormMatrix ∧ PullbackFamilyExists ∧ D1) ∧ (RestrictionCompositionFormRules → PullbackFamilyExists → UnramifiedMapRows) ∧ (RestrictionCompositionFormRules → ExistsFormMatrix → OrderOfZeroOfForms → UnramifiedMapRows → RowVanishingOffWalls → LayerElementsStatement) ∧ (RestrictionCompositionFormRules → InfiniteZerosVanishing → LayerElementsStatement → ElementsSeenByOpenHoms → D1 → DD) ∧ (CountableConstantsSpecialise → CountableFamilySpecialisation ∧ AffineModelOfSource) ∧ (RestrictionCompositionFormRules → ExistsFormMatrix → OrderOfZeroOfForms → UnramifiedMapRows → GenericPointsLieOnCurves → TargetOverLimitField → AffineModelOfSource → SourcePointsOnTargetCurve) ∧
  (RestrictionCompositionFormRules → InfiniteZerosVanishing → CountableFamilySpecialisation → SourcePointsOnTargetCurve → FormMapOverConstants) ∧ (FormMapOverConstants → I3 → CompleteTargetForStructures) ∧ (F1 → F2 → F3) ∧ (RestrictionCompositionFormRules → F1 → F3 → FZ) ∧ (FZ → CompleteTargetForStructures → CompleteTargetCase) ∧ (RestrictionCompositionFormRules → LF → InducingIsomorphismUnique → LevelCompatibility) ∧ (RestrictionCompositionFormRules → DD → FZ → ExistsUnramifiedContinuousMap → RetractOfSurfaceGroup → LF → CompleteTargetCase → LevelCompatibility → NonabelianMapGeometricIff)
end ProPGrothendieck.HyperbolicCurves
