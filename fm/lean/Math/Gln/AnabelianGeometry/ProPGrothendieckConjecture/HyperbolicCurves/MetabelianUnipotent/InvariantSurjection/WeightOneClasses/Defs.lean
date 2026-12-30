import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.ClassImageUpToCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q)
def isWeightOneBasis {n : ℕ} (l : Fin n → Q → ℂ_[p]) (g : Fin n → X.Ω) : Prop := LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) ∧
  (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], c = ∑ i, b i • l i
def weightOneFormProperties : Prop := (∀ V, ∃ G, A.Lw ⊤ G ∧ A.IsRegularAtPlace ⊤ G V) ∧ (∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0) ∧ A.NonhyperellipticSeparation ∧ (∀ G m (V : Fin m → A.P), A.IsZeroSetRepresentatives ⊤ G V → 3 ≤ m) ∧
  ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ A.J, s • V = V → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (A.π s) = 0) → A.π s = 1
def Cu.enlargeMarkedValues (B : Set (Qb p)) (h : A.B ⊆ B) (f : B.Finite) : Cu X Q := ⟨A.t, B, A.J, A.π, ⟨A.mp.rc.1, f, A.mp.rc.2.2.1, rfl, A.mp.rc.2.2.2.2.1, A.mp.rc.2.2.2.2.2.1,
  fun V v => A.mp.rc.2.2.2.2.2.2 V ⟨v.1, v.2.1, fun m => v.2.2 (h m)⟩⟩, A.mp.ft, A.mp.ne.mono h, A.mp.mul, A.mp.con, fun V v => A.mp.ur V ⟨v.1, v.2.1, fun m => v.2.2 (h m)⟩⟩
end
def Z5G : Prop := A0' fun _ _ _ _ _ _ A _ _ => weightOneFormProperties A
def Z5B : Prop := ForAllCurvePairsWithMap fun p _ X _ Q _ _ _ _ A₀ A u => weightOneFormProperties A ∧ weightOneFormProperties A₀ ∧ ∃ (n : ℕ) (l : Fin n → Q → ℂ_[p]) (g G : Fin n → X.Ω), 6 ≤ n ∧ isWeightOneBasis A l g ∧ isWeightOneBasis A₀ (fun i => u (l i)) G
def Z5M : Prop := ForAllCurvePairsWithMap fun p _ X _ _ _ _ _ _ A₀ A u => (∃ᶠ z in A₀.𝓩, ∃ z', IsParallelPair A₀ A u z z') → ∃ (θ : X.Ω ≃ₐ[Qb p] X.Ω) (τ : X.Au), (∀ x, τ x = θ x) ∧ (∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) ∧
  ∀ᶠ z in A₀.𝓩, ∃ W : A.P, τ • W.1 = z.1 ∧ IsParallelPair A₀ A u z W
def Z5C : Prop := ForAllCurvePairsWithMap fun _ _ X P Q _ _ _ _ A₀ A _ => ∀ τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃, (∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) → ∃ (B : _) (h : A₀.B ⊆ B) (f : B.Finite) (R : Type) (_ : Group R) (_ : TopologicalSpace R)
  (_ : IsTopologicalGroup R) (_ : CompactSpace R) (_ : T2Space R) (_ : TotallyDisconnectedSpace R) (A₂ : Cu X R) (φ : R →* P) (ψ : R →* Q),
    A₂.IsProPGroupOfCurve₂ ∧ (A₀.enlargeMarkedValues B h f).IsComposedWith A₂ φ ∧ Continuous φ ∧ Continuous ψ ∧ ∀ s ∈ A₀.J, A.π (τ⁻¹ * s * τ) = ψ (A₂.π s)
def Z5T : Prop := ForAllCurvePairsWithMap fun _ _ _ _ _ _ _ _ _ A₀ A u => ZerosMatchOnStableLines A₀ A u → ∀ B h f, ZerosMatchOnStableLines (A₀.enlargeMarkedValues B h f) A u
def Z5L : Prop := ForAllCurvePairsWithMap fun _ _ X P Q _ _ _ _ A₀ A u => ZerosMatchOnStableLines A₀ A u → ∀ (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  (A₂ : Cu X R) (φ : R →* P) (ψ : R →* Q) e, A₂.IsProPGroupOfCurve₂ → A₀.IsComposedWith A₂ φ → (∀ l, A₀.HasWeight₂ ⊤ 1 l → A₂.HasWeight₂ ⊤ 1 (l ∘ φ)) → keepsWeightOneWithNearCocycle A₂ A ψ e → ∀ S ∈ A₀.𝓩, ∃ (z : Fin 3 → A₀.P) (z' : Fin 3 → A.P), ∀ j k, j ≠ k →
    ¬ A.AreConjugatePlaces₂ ⊤ (z' j) (z' k) ∧ z j ∈ S ∧ (IsParallelPair A₀ A u (z j) (z' j) ∨ IsParallelPair A₀ A u (z k) (z' j)) ∧
      ((∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A₂.bz 1 (u l ∘ φ - l ∘ ψ) ≠ 0) → ∀ w : A₂.P, w.1 = (z j).1 → isClassImageUpToCocycle A₂ A ψ e w (z' j) → IsParallelPair A₀ A u (z k) (z' j))
end ProPGrothendieck.HyperbolicCurves
