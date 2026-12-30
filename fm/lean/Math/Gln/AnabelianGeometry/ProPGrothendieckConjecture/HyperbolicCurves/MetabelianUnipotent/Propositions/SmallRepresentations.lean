import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
def SmallRepresentationBound : Prop := ForAllClosedCurveFields fun p _ X => ∃ ε > (0 : ℝ), ∀ t B J n, J ≤ X.PointwiseFixingSubgroup {t} → ∀ V ∈ X.PP t Bᶜ, ∃ M : ℝ, ∀ ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p], IsUnramifiedContinuousRep X t B J ρ → (∀ s ∈ J, ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε) → ∀ i j, ‖th X t ρ V i j‖ ≤ M
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) {h : ℕ} (x : Ix h → Q)
def IsFirstOrderDeformation₂ (ψ m c d : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c ∧ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m ∧ Continuous d ∧ ∀ a b, d (a * b) = d a + ψ a * d b + ψ a * m a * c b
def Cu.co (ψ m c d : Q → ℂ_[p]) (V : A.P) : ℂ_[p] := th X A.t (fun s => !![ψ (A.π s), ψ (A.π s) * m (A.π s), d (A.π s); 0, ψ (A.π s), c (A.π s); 0, 0, 1]) V 0 2
def Cu.HasDistinguishingStableLine (l : Q → ℂ_[p]) {m : ℕ} (V : Fin (m + 1) → A.P) : Prop := IsBoundedHom ⊤ l ∧ A.HasWeight₂ ⊤ 1 l ∧ (∃ G, A.IsZeroSetRepresentatives ⊤ G V ∧ ∀ W, A.bz 1 l W = X.ev W G) ∧ ∀ i, ∀ c ∈ Set.range l, A.IsBoundaryOfFourPointClass ⊤ l ![V 0, V i, V 0, V 0] c → i = 0
def Cu.PreservesOrthogonalVanishing (ξ : (Q → ℂ_[p]) → Q → ℂ_[p]) : Prop := ∀ l m (V : Fin (m + 1) → A.P), A.HasDistinguishingStableLine l V → A.bz 1 (ξ l) (V 0) = 0 → ∀ l', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l' → sy (l ∘ x) (l' ∘ x) = 0 → A.bz 1 l' (V 0) = 0 → A.bz 1 (ξ l') (V 0) = 0
end
def RowDerivativeAnalytic : Prop := A1' fun p _ _ Y A _ x => ∀ l m i j V, IsBoundedHom ⊤ l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → ∃ f ∈ ExponentialSumRing (Set.range l), (∃ M, Bd (p : ℝ)⁻¹ M f) ∧ ∀ (z : ℂ_[p]) (ψ : Y.Q → ℂ_[p]), ‖z‖ < (p : ℝ)⁻¹ → (∀ a, ψ a = exp (z * l a)) →
  ∃ d, IsFirstOrderDeformation₂ ψ (z • m) (kc ⊤ x i ψ j) d ∧ d ∘ x = kv i j ((ψ * z • m) ∘ x) ∧ A.co ψ (z • m) (kc ⊤ x i ψ j) d V = sv f z
def G6 : Prop := A2' fun p _ X Y₀ Y A₀ A _ _ x => ScalarActionNearOne A₀ A → ∃ S : Set X.Ω, S.Finite ∧ ∀ (θ : MulAut Y₀.Q × MulAut Y.Q →₀ ℂ_[p]) (k : ℕ), (∀ e ∈ θ.support, ∃ s ∈ X.PointwiseFixingSubgroup S, A₀.IsCompatibleAutomorphismPair s e.1 ∧ A.IsCompatibleAutomorphismPair s e.2) →
  (HoldsNearIdentity₃ X fun s => ∀ μ, A₀.IsCompatibleAutomorphismPair s μ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → lw (θ.mapDomain Prod.fst) (X.res s • l ∘ μ.symm) ∘ μ = zC p (X.χ s) ^ k • X.res s • lw (θ.mapDomain Prod.fst) l) → A.PreservesOrthogonalVanishing x (lw (θ.mapDomain Prod.snd))
def IsLinearOnHoms {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (ξ : (Q → ℂ_[p]) → Q → ℂ_[p]) : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (ξ l) ∧ ∀ (a : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → ξ (a • l + m) = a • ξ l + ξ m
def G3 : Prop := A1' fun p _ X Y A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ ξ : (Y.Q → ℂ_[p]) → _, IsLinearOnHoms ξ → (∀ k l, A.HasWeight₂ ⊤ k l → A.HasWeight₂ ⊤ k (ξ l)) → (∃ (μ : ℂ_[p]) (W : X.ValuationRings), IsPlaceTrivialOnConstants ℚ_[p] W ∧ W ∉ X.PP A.t A.Bᶜ ∧
    ∀ l G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.Lw ⊤ G → (∀ V, A.bz 1 l V = X.ev V G) → ¬ A.IsRegularAtPlace ⊤ G W → A.bz 1 (ξ l) = μ • A.bz 1 l) ∨
  ∃ᶠ W in A.𝓩, ∃ (l : _) (m : ℕ) (V : Fin (m + 1) → A.P), V 0 = W ∧ A.HasDistinguishingStableLine l V ∧ A.bz 1 (ξ l) W = 0
def ExistsOtherParameter : Prop := A1' fun p _ X Y A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → ∃ (A' : Cu X Y.Q) (w : X.Ω), A'.J = A.J ∧ A'.π = A.π ∧ A'.NonhyperellipticSeparation ∧ W ∈ X.PP A'.t A'.Bᶜ ∧ (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (A.bz 1 l = 0 ↔ A'.bz 1 l = 0)) ∧
  ∀ l G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.Lw ⊤ G → (∀ V, A.bz 1 l V = X.ev V G) → A'.Lw ⊤ (w * G) ∧ (∀ V, A'.bz 1 l V = X.ev V (w * G)) ∧ (W ∉ X.PP A.t A.Bᶜ → (A.IsRegularAtPlace ⊤ G W ↔ X.ev W (w * G) ≠ 0))
def SmallRepresentationImplications : Prop := (SmallRepresentationBound → RowDerivativeAnalytic) ∧ (RowDerivativeAnalytic → D2' → G6) ∧ (DiscClassesNotFinitelyGenerated → GenericZerosParallelPair → G3) ∧ (NonhyperellipticGenusSixCondition → D2' → G3 → G6 → ExistsOtherParameter → ScalarOnFormsGeneral)
end ProPGrothendieck.HyperbolicCurves
