import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
def IsRamifiedOnlyAtPuncture {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (T : BranchedGaloisCover k Q) (g : ℕ) (x : Q) (P : Place k T.KK) : Prop :=
  IsFunctionFieldOfGenus k (fx k T.af ⊤) g ∧ (∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P ↔ d ∈ Cyc x) ∧ ∀ (O : Place k T.KK) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f P O
def ForallBranchedGaloisCover (S : ∀ (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], BranchedGaloisCover k Q → Prop) : Prop :=
  ∀ (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] T, S k Q T
def OncePuncturedCurveTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (k M : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] g (V : Place k M), Nonempty (k →+* Qb p) → 2 ≤ g → IsFunctionFieldOfGenus k M g →
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → Q) (u : Multiplicative ℤ_[p] →* Q)
    (T : BranchedGaloisCover k Q) (P : _) (μ : M ≃ₐ[k] fx k T.af ⊤), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ SurfaceActionLimitTower.F1 p a b ∧ Continuous u ∧ u (.ofAdd 1) = rel a b ∧ IsRamifiedOnlyAtPuncture T g (rel a b) P ∧ (∀ z, (μ z).1 ∈ P.1 ↔ z ∈ V.1) ∧
    ∀ (σ : k ≃+* k) (θ : RingAut M), (∀ c, θ (algebraMap k M c) = algebraMap k M (σ c)) → PreservesValuationSubring₃ θ V.1 → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, τ (μ z) = μ (θ z)
def GroupOfModelExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover X.Ω Q) (t : X.Ω) (B : Finset T.KK),
  Transcendental (Qb p) t → adjoin X.Ω B = fx X.Ω T.af ⊤ → (∀ s ∈ X.PointwiseFixingSubgroup {t}, ∃ τ κ, T.LiesOverWithActionFixing s τ κ B) → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (j : Q →* E) (κ : E →* MulAut Q) (π : E →* X.Au), Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ (∀ z, IsOpen {e | π e z = z}) ∧ π.ker = j.range ∧ π.range = X.PointwiseFixingSubgroup {t} ∧
    ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B
def CappedTower : Prop := ForallBranchedGaloisCover fun k Q _ _ _ _ _ _ T => ∀ (R : Type) [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] g x P (q : Q →* R), x ≠ 1 → IsRamifiedOnlyAtPuncture T g x P → Continuous q → Function.Surjective q → q.ker = SurfaceGroupOuterActions.K.Kx x →
  ∃ (T₁ : BranchedGaloisCover k R) (i : T₁.KK →ₐ[k] T.KK), T₁.IsFreeOnPlacesWithGenus g ∧ (fx k T₁.af ⊤).map i = fx k T.af ⊤ ∧ ∀ (σ : k ≃+* k) τ κ, T.LiesOverWithActionFixing σ τ κ ∅ → Continuous κ ∧ (∃ f, f⁻¹ * κ x * f ∈ Cyc x) ∧
    (∃ τ₁ κ₁, T₁.LiesOverWithActionFixing σ τ₁ κ₁ ∅ ∧ ∀ z, i (τ₁ z) = τ (i z)) ∧ ∀ τ₁ κ₁, T₁.LiesOverWithActionFixing σ τ₁ κ₁ ∅ → (∀ z ∈ fx k T₁.af ⊤, i (τ₁ z) = τ (i z)) → ∃ d, ∀ y, q (κ y) = d * κ₁ (q y) * d⁻¹
def HyperellipticOpenImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover X.Ω Y.Q) (t : X.Ω) (B : Finset X.Ω) (x y : T.KK), Transcendental (Qb p) t →
  B = insert t (Finset.univ.image fun i : Fin (2 * Y.g) => X.c ((i : ℕ) + 1)) → T.IsFreeOnPlacesWithGenus Y.g → y ≠ 0 → y ^ 2 = ∏ b ∈ B, (x - algebraMap _ _ b) → X.Ω⟮x, y⟯ = fx X.Ω T.af ⊤ →
  relfinrank X.Ω⟮x⟯ (fx X.Ω T.af ⊤) = 2 → IsUnramifiedOutside₄ x B → IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) → (∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y) →
  ∃ (Z : Ac Y) (π : _) (Φ : _), Z.ActsOnTowerOverBase π T Φ ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ (∀ e, Φ e x = x ∧ Φ e y = y) ∧ Z.HasOpenImage₂
def GoodReductionInertiaInner : Prop := ForallBranchedGaloisCover fun k _ _ _ _ _ _ _ T => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀) (x : fx k T.af ⊤) (B : Finset k), IsResidueMap₂ O π → IsUnramifiedOutside₄ x B →
  (∀ (P : Place k T.KK) d, x.1 ∈ P.1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d P P → d = 1) → (∀ b ∈ B, b ∈ O) → Set.InjOn π B → ∃ R, LiesOverGaussPoint O x.1 R ∧ ∀ σ τ κ (F : Subfield T.KK), T.LiesOverWithActionFixing σ τ κ ∅ → Algebra.IsAlgebraic F T.KK →
    (∀ z ∈ F, z ∈ fx k T.af ⊤ ∧ τ z = z) → (∀ z ∈ fx k T.af ⊤, z ∈ R → R.valuation (τ z - z) < 1) → ∃ q, κ = MulAut.conj q
def OncePuncturedFamilyOpenImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) t g, p ≠ 2 → Transcendental (Qb p) t → 2 ≤ g → ∃ (Q E : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
  (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (a b : Fin g → Q) (u : Multiplicative ℤ_[p] →* Q) (j : Q →* E) (κ : E →* MulAut Q)
  (π : E →* X.Au) (N : ℕ), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ SurfaceActionLimitTower.F1 p a b ∧ Continuous u ∧ u (.ofAdd 1) = rel a b ∧ Continuous j ∧ Function.Injective j ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
  (∀ z, IsOpen {e | π e z = z}) ∧ π.ker = j.range ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ (∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (X.res (π e)) : ℤ_[p]ˣ)) * q⁻¹) ∧
  (∀ v w : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p v w l m = om p a b l m) →
    (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / b i)).toAdd) →
    ∃ e, X.res (π e) = 1 ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (v i) ∧ l (κ e (b i)) = l (w i)) ∧
  ∀ V ∈ X.PP t (Set.range fun i : Fin (2 * g) => ((i : ℕ) + 1 : Qb p))ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ κ e = 1
end ProPGrothendieck.SurfaceActionWeightCriterion
