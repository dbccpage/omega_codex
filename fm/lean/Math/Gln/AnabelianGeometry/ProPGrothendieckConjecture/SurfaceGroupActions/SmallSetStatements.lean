import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PointStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.DecompositionGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
open scoped Pointwise Matrix IntermediateField
def IsSmallSet {k : Type} : ∀ d : ℕ, Set (Fin d → k) → Prop
  | 0, N => N = ∅
  | d + 1, N => {a | ¬ IsSmallSet d {y | Fin.cons a y ∈ N}}.Countable
section
variable (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω)
def CoordinateIntegralClosure : Subalgebra k Ω := (integralClosure (Algebra.adjoin k (Set.range t)) Ω).restrictScalars k
def tA (i : Fin d) : CoordinateIntegralClosure k t := ⟨t i, isIntegral_algebraMap (x := (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))⟩
abbrev RationalPoints₂ : Type := CoordinateIntegralClosure k t →ₐ[k] k
variable {k t}
def tx (x : RationalPoints₂ k t) (i : Fin d) : k := x (tA k t i)
def MovesPointTo₃ (s : Ω → Ω) (σ : k → k) (x y : RationalPoints₂ k t) : Prop := ∀ a b : CoordinateIntegralClosure k t, b.1 = s a → y b = σ (x a)
def LiesOverLine (P : Ideal (CoordinateIntegralClosure k t)) (i : Fin d) : Prop := P.IsPrime ∧ ∀ j, (∃ a, tA k t j - algebraMap k _ a ∈ P) ↔ j ≠ i
def IdealZeroLocus (P : Ideal (CoordinateIntegralClosure k t)) : Set (RationalPoints₂ k t) := {x | ∀ a ∈ P, x a = 0}
def sp {n : Type} {m : ℕ} (v : Fin m → n → CoordinateIntegralClosure k t) (x : RationalPoints₂ k t) : Submodule k (n → k) := Submodule.span k (Set.range fun a i => x (v a i))
def HoldsOffSmallSet (R : RationalPoints₂ k t → Prop) : Prop := IsSmallSet d (tx '' {x | ¬ R x})
end
def ForAllUncountableClosedFields (T : ∀ (k : Type) [Field k], ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k] (d : ℕ), T k d
def SmallSetProperties : Prop := ForAllUncountableClosedFields fun k _ d => ¬ IsSmallSet d (Set.univ : Set (_ → k)) ∧ (∀ N N' : Set (_ → k), N ⊆ N' → IsSmallSet d N' → IsSmallSet d N) ∧ (∀ (I : Type) [Countable I] (N : I → Set (_ → k)), (∀ i, IsSmallSet d (N i)) → IsSmallSet d (⋃ i, N i)) ∧
  (∀ f : MvPolynomial (Fin d) k, f ≠ 0 → IsSmallSet d {y | eval y f = 0}) ∧ ∀ (σ : k ≃ k) N, IsSmallSet d N → IsSmallSet d {y | σ ∘ y ∈ N}
def SeparatelyRationalIsRational : Prop := ForAllUncountableClosedFields fun k _ d => ∀ c : (Fin d → k) → k, (∀ i y, ∃ f g : Polynomial k, g ≠ 0 ∧ ∀ᶠ a in cofinite, c (Function.update y i a) * g.eval a = f.eval a) →
  ∃ f g : MvPolynomial (Fin d) k, g ≠ 0 ∧ IsSmallSet d {y | c y * eval y g ≠ eval y f}
def GenericSequenceInNonSmallSet : Prop := ForAllUncountableClosedFields fun k _ d => ∀ N : Set (Fin d → k), ¬ IsSmallSet d N → ∃ y : ℕ → N, ∀ f : MvPolynomial (Fin d) k, f ≠ 0 → ∀ᶠ l in atTop, eval (y l).1 f ≠ 0
def RLD : Prop := ForAllUncountableClosedFields fun k _ d => ∀ (n : Type) [Fintype n] (J : (Fin d → k) → Submodule k (n → k)),
  (∀ i y, ∃ (m : ℕ) (v : Fin m → n → Polynomial k), ∀ᶠ a in cofinite, J (Function.update y i a) = Submodule.span k (Set.range fun b j => (v b j).eval a)) →
  ∃ (m : ℕ) (v : Fin m → n → MvPolynomial (Fin d) k), IsSmallSet d {y | J y ≠ Submodule.span k (Set.range fun b j => eval y (v b j))}
def ForAllClosedExtensionsWithCoordinates (T : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (d : ℕ), (Fin d → Ω) → Prop) : Prop := ForAllUncountableClosedFields fun k _ d => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (t : Fin d → Ω), IsTranscendenceBasis k t → T k Ω d t
def RationalPointProperties : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => (∀ y, ∃ x : RationalPoints₂ k t, tx x = y) ∧ (∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ i, s (t i) = t i) → (∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) →
    (∀ a ∈ CoordinateIntegralClosure k t, s a ∈ CoordinateIntegralClosure k t) ∧ ∀ x : RationalPoints₂ k t, ∃! y, MovesPointTo₃ s σ x y) ∧ (∀ x y : RationalPoints₂ k t, tx x = tx y → ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id x y) ∧
  (∀ a : CoordinateIntegralClosure k t, a ≠ 0 → ∃ f : MvPolynomial _ k, f ≠ 0 ∧ ∀ x : RationalPoints₂ k t, x a = 0 → eval (tx x) f = 0) ∧ (∀ z : Ω, ∃ f : MvPolynomial _ k, f ≠ 0 ∧ aeval t f * z ∈ CoordinateIntegralClosure k t) ∧
  (∀ (x : RationalPoints₂ k t) i, ∃ P, LiesOverLine P i ∧ x ∈ IdealZeroLocus P) ∧ ∀ (P : Ideal (CoordinateIntegralClosure k t)) i, LiesOverLine P i → ∀ a, ∃ x ∈ IdealZeroLocus P, tx x i = a
def SumsOverLinePoints : Prop := ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ (P : Ideal (CoordinateIntegralClosure k t)) i (n : Type) [Fintype n] m (w : Fin m → n → CoordinateIntegralClosure k t), LiesOverLine P i → ∃ (m' : ℕ) (v : Fin m' → n → Polynomial k),
  ∀ᶠ a in cofinite, ⨆ x ∈ {x ∈ IdealZeroLocus P | tx x i = a}, sp w x = Submodule.span k (Set.range fun b j => (v b j).eval a)
def AlgebraicOfAlgebraicOnLines : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ (n : Type) [Fintype n] (J : RationalPoints₂ k t → Submodule k (n → k)) (S : Finset Ω), (∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → (∀ i, s (t i) = t i) → ∀ x y, MovesPointTo₃ s id x y → J x = J y) →
  (∀ P i, LiesOverLine P i → ∃ (m : ℕ) (v : Fin m → n → CoordinateIntegralClosure k t), ∀ᶠ a in cofinite, ∀ x ∈ IdealZeroLocus P, tx x i = a → J x = sp v x) → ∃ (m : ℕ) (v : Fin m → n → CoordinateIntegralClosure k t), HoldsOffSmallSet fun x => J x = sp v x
def SpanOffSmallSet : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ (n : Type) [Fintype n] m (v : Fin m → n → CoordinateIntegralClosure k t) (w : n → CoordinateIntegralClosure k t), (HoldsOffSmallSet fun x => (fun i => x (w i)) ∈ sp v x) →
  (fun i => (w i).1) ∈ Submodule.span Ω (Set.range fun a i => (v a i).1)
def PointConnectedness : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ (R : RationalPoints₂ k t → Prop) (S : Finset Ω), (∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → (∀ i, s (t i) = t i) → ∀ x y, MovesPointTo₃ s id x y → R x → R y) →
  (∀ P i, LiesOverLine P i → ∀ x ∈ IdealZeroLocus P, ∀ y ∈ IdealZeroLocus P, R x → R y) → ∀ x y, R x → R y
section
variable {p : ℕ} [Fact p.Prime] {Ω E : Type} [Field Ω] (π : E → Ω → Ω) {G : ℕ → Type} [∀ l, Group (G l)] [∀ l, Fintype (G l)] (κ' : ∀ l, E → MulAut (G l)) {h : ℕ → ℕ} (R : ℕ → ℕ)
  (ρ : ℕ → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (F : ℕ → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p))
def FormLimitDefinedEquivariant : Prop := ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (μ : (ℕ → Qb p) →+* K) (U : Ultrafilter ℕ) (x : Ω →+* K)
  (ρ' : ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) K) (F' : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) K), Function.Surjective μ ∧ (∀ f, μ f = 0 ↔ ∀ᶠ i in U, f i = 0) ∧ Nonempty (K →+* Qb p) ∧
    (∀ l, IsUltralimit μ (ρ · l) (F · l) (ρ' l) (F' l) ∧ C.IsFormWithoutRadical (R l) (F' l) ∧ (∀ q, q ∈ ProjectiveFixedPointElements (ρ' l) (F' l) ↔ ∀ᶠ i in U, q ∈ ProjectiveFixedPointElements (ρ i l) (F i l)) ∧ ∀ n, IsDefinedOverRange x (GridRelations (h l) (R l) (ρ' l) (F' l) n)) ∧
    ∀ e, ∃ τ : K ≃+* K, (∀ f, τ (x f) = x (π e f)) ∧ ∀ l, Eqv (fun q => (ρ' l q).map τ) (map (τ : K →+* K) (F' l)) (fun q => ρ' l (κ' l e q)) (F' l)
end
def GenericPointStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω E : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Qb p) Ω] d (t : Fin d → Ω) (π : E → Ω ≃+* Ω) (σ : E → Qb p ≃+* Qb p) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)]
  (κ' : ∀ l, E → MulAut (G l)) (h R : ℕ → ℕ) (ρ : RationalPoints₂ (Qb p) t → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (F : RationalPoints₂ (Qb p) t → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)), IsTranscendenceBasis (Qb p) t →
  (∀ e, (∀ i, π e (t i) = t i) ∧ ∀ c, π e (algebraMap _ Ω c) = algebraMap _ Ω (σ e c)) → (∀ l, 2 ≤ h l ∧ (∀ x, C.IsFormWithoutRadical (R l) (F x l)) ∧ ∀ n, (∃ (m : ℕ) (v : Fin m → _), HoldsOffSmallSet fun x => GridRelations (h l) (R l) (ρ x l) (F x l) n = sp v x) ∧
    ∀ e x y, MovesPointTo₃ (π e) (σ e) x y → GridRelations (h l) (R l) (fun q => (ρ x l q).map (σ e)) (map (σ e : _ →+* _) (F x l)) n = GridRelations (h l) (R l) (fun q => ρ y l (κ' l e q)) (F y l) n) →
  ∀ N : Set (RationalPoints₂ (Qb p) t), ¬ IsSmallSet d (tx '' N) → ∃ x : ℕ → N, FormLimitDefinedEquivariant (π ·) κ' R (fun i => ρ (x i)) fun i => F (x i)
def ConclusionForAnySetOfPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω], C.ForAllGaloisExtensionsBy p Ω Y.Q (tp Y.a) (tp Y.b) fun _ E _ _ _ _ j π κ => ∀ (X : Type) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)]
  (r : ∀ l, Y.Q →* G l) (κ' : ∀ l, E → MulAut (G l)) (h R : ℕ → ℕ) (ρ : X → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (F : X → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)), C.KernelsFormBasis r →
  (∀ l e q, r l (κ e q) = κ' l e (r l q)) → (∀ l, 2 ≤ h l ∧ ∀ x, C.IsFormWithoutRadical (R l) (F x l)) → (∀ x, C.AreFormsOfSmoothTower r (ρ x) (F x) Y.g ∨ HasCyclicFixedElements r (ρ x) (F x)) →
  (∀ (I : Type) [Countable I] (N : I → Set X), ⋃ i, N i = Set.univ → ∃ (i : I) (x : ℕ → N i), FormLimitDefinedEquivariant (π ·) κ' R (fun n => ρ (x n)) fun n => F (x n)) → HasNoFiniteCyclicOrbit j → IsCompleteCurveGroup₂ p π
structure HigherBaseExtension {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) where
  (Ω F : Type)
  [f : Field Ω] [f0 : Field F] [a0 : Algebra F Ω] [a1 : Algebra (Qb p) Ω] [cl : IsAlgClosed Ω] [al : Algebra.IsAlgebraic F Ω]
  d : ℕ
  t : Fin d → Ω
  S : Finset Ω
  π : Z.E →* (Ω ≃ₐ[F] Ω)
  De : RationalPoints₂ (Qb p) t → Subgroup Z.E
  tb : IsTranscendenceBasis (Qb p) t
  con : Continuous π ∧ Function.Surjective π ∧ π.ker = Z.j.range
  gen : (algebraMap F Ω).fieldRange = Subfield.closure (Set.range t ∪ S ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c))
  pr : ∀ e c, π e (algebraMap (Qb p) Ω c) = algebraMap _ Ω (Z.pr e c)
  de : ∀ x e, e ∈ De x ↔ MovesPointTo₃ (π e) (Z.pr e) x x
  unr : ∀ x, ∀ e ∈ De x, Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q
attribute [instance] HigherBaseExtension.f HigherBaseExtension.f0 HigherBaseExtension.a0 HigherBaseExtension.a1 HigherBaseExtension.cl HigherBaseExtension.al
def HasGermIn {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) (Z' : Ac Y) (A' : Subgroup Z'.E) : Prop := ∀ U : OpenSubgroup Z'.E, Z.HoldsNearOne A fun e => ∃ e' ∈ A', e' ∈ U ∧ Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e
def ForAllHigherBases (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), HigherBaseExtension Z → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y Z W, T p Y Z W
def DecompositionGroupConj : Prop := ForAllHigherBases fun _ _ _ Z W => ∀ x, Z.Lo (W.De x) ∧ ∀ e y, MovesPointTo₃ (W.π e) (Z.pr e) x y → W.De y = (W.De x).map (MulAut.conj e).toMonoidHom
def CommonOpenPartGerm : Prop := SurfaceActionWeightCriterion.AA fun _ _ Y Z A => ∀ (Z' : Ac Y) A' (D : Subgroup Z.E) (φ : D →* Z'.E), Z'.Lo A' → IsClosed (D : Set Z.E) → Continuous φ → (∀ q, ∃ e : D, e.1 = Z.j q ∧ φ e = Z'.j q) →
  (∀ e, Z'.pr (φ e) = Z.pr e ∧ Z'.κ (φ e) = Z.κ e) → (∀ e' ∈ A', ∃ e : D, e.1 ∈ A ∧ φ e = e') → (∀ e : D, e.1 ∈ A → φ e ∈ A') → HasGermIn Z A Z' A' ∧ HasGermIn Z' A' Z A
def LineField₂ : Prop := ForAllHigherBases fun p _ _ _ W => ∀ P i, LiesOverLine P i → ∃ (X : SenTheoryCharts.ClosedCurveField p) (l : CoordinateIntegralClosure (Qb p) W.t →ₐ[Qb p] X.Ω), RingHom.ker l = P ∧ Transcendental (Qb p) (l (tA _ _ i)) ∧
  (∀ z, z ∈ l.range ↔ ∀ V ∈ X.PP (l (tA _ _ i)) Set.univ, z ∈ V) ∧ (∀ x ∈ IdealZeroLocus P, ∃ V ∈ X.PP (l (tA _ _ i)) Set.univ, ∀ a, x a = X.ev V (l a)) ∧
  ∃ (D : Subgroup (W.Ω ≃ₐ[W.F] W.Ω)) (φ : D →* X.Au) (S : Set X.Ω), IsClosed (D : Set (W.Ω ≃ₐ[W.F] W.Ω)) ∧ (∀ s, s ∈ D ↔ ∀ a b : CoordinateIntegralClosure (Qb p) W.t, b.1 = s a → (b ∈ P ↔ a ∈ P)) ∧
    (∀ (s : D) (a b : CoordinateIntegralClosure (Qb p) W.t), b.1 = s.1 a → l b = φ s (l a)) ∧ S.Finite ∧ l (tA _ _ i) ∈ S ∧ φ.range = X.PointwiseFixingSubgroup S ∧ ∀ z, IsOpen {s | φ s z = z}
def RestrictionToLine₂ : Prop := ForAllHigherBases fun p _ Y Z W => ∀ P i, LiesOverLine P i → ∃ (Z' : Ac Y) (W' : UnramifiedBaseExtension Z') (l : CoordinateIntegralClosure (Qb p) W.t →ₐ[Qb p] W'.X.Ω) (x : W'.X.ValuationRings → RationalPoints₂ (Qb p) W.t), l (tA _ _ i) ∈ W'.S ∧ Transcendental (Qb p) (l (tA _ _ i)) ∧
  W'.P = W'.X.PP (l (tA _ _ i)) Set.univ ∧ (∀ z, z ∈ l.range ↔ ∀ V ∈ W'.P, z ∈ V) ∧ x '' W'.P = IdealZeroLocus P ∧
  ∀ V ∈ W'.P, (∀ a, x V a = W'.X.ev V (l a)) ∧ HasGermIn Z (W.De (x V)) Z' (W'.De V) ∧ HasGermIn Z' (W'.De V) Z (W.De (x V))
def RelationsAlgebraicOnCurve : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun p _ Y Z W => ∀ (G : Type) [Group G] [Fintype G] h (r : Y.Q →* G) (x : Ix h → Y.Q) X t₀ (ρ : W.X.ValuationRings → G →* _) (F : W.X.ValuationRings → _) n, ∀ u ∈ W.S, Transcendental (Qb p) u → IsDeepLayerWithGenerators p Y.g r x →
  (∀ e q, r (Z.κ e q) = 1 ↔ r q = 1) → (∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HoldsNearOne (W.De V) Z.H2 ∧ ∃ S ω, Z.IsBoundedFibreOverLine (W.De V) X t₀ S ∧ IsLayerChowData (h := h) S r ω (ρ V) (F V)) →
  ∃ (m : ℕ) (v : Fin m → _ → W.X.Ω), (∀ b i, ∀ V ∈ W.X.PP u Set.univ, v b i ∈ V) ∧ ∀ᶠ a in cofinite, ∀ V ∈ W.X.PP u {a}, GridRelations h (4 * h - 4) (ρ V) (F V) n = Submodule.span _ (Set.range fun b i => W.X.ev V (v b i))
def FiniteQuotientEquivariance : Prop := SurfaceActionWeightCriterion.AA fun p _ Y Z A => ∀ (G : Type) [Group G] [Fintype G] h (r : Y.Q →* G) (x : Ix h → Y.Q) X t₀ e A' (κ' : MulAut G) S S' ω ω' ρ ρ' F F' n, IsDeepLayerWithGenerators p Y.g r x → A' = A.map (MulAut.conj e).toMonoidHom → Z.Lo A' → Z.HasWeightsZeroOne₂ A' →
  Z.HoldsNearOne A' Z.H2 → (∀ q, r (Z.κ e q) = κ' (r q)) → Z.IsBoundedFibreOverLine A X t₀ S → Z.IsBoundedFibreOverLine A' X t₀ S' → IsLayerChowData (h := h) S r ω ρ F → IsLayerChowData (h := h) S' r ω' ρ' F' →
  GridRelations h (4 * h - 4) (fun q => (ρ q).map (Z.pr e)) (map (Z.pr e : Qb p →+* Qb p) F) n = GridRelations h (4 * h - 4) (fun q => ρ' (κ' q)) F' n
def WeightsSpreadOverPoints : Prop := ForAllHigherBases fun _ _ _ Z W => ∀ x y, Z.HasWeightsZeroOne₂ (W.De x) ∧ Z.HoldsNearOne (W.De x) Z.H2 → Z.HasWeightsZeroOne₂ (W.De y) ∧ Z.HoldsNearOne (W.De y) Z.H2
def HigherBaseCore : Prop := ForAllHigherBases fun p _ _ Z W => (∀ x, Z.HasWeightsZeroOne₂ (W.De x) ∧ Z.HoldsNearOne (W.De x) Z.H2) → HasNoFiniteCyclicOrbit Z.j → IsCompleteCurveGroup₂ p W.π
def LineChainsDenseConjugates : Prop := ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ (x y : RationalPoints₂ k t) (S : Finset Ω), ∃ (z : RationalPoints₂ k t) (s : Ω ≃ₐ[k] Ω), (∀ a ∈ S, s a = a) ∧ (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id z y ∧
  Relation.ReflTransGen (fun u v => ∃ P i, LiesOverLine P i ∧ u ∈ IdealZeroLocus P ∧ v ∈ IdealZeroLocus P) x z
def BasePointGroupData : Prop := ForAllHigherBases fun p _ _ Z W => 1 ≤ W.d → ∀ x, ∃ r : _ →* padicAbsGaloisGroup p, r.comp W.π = Z.pr ∧ SurfaceGroupOuterActions.C.isBasePointData r ((W.De x).map W.π) fun s => ∃ y : RationalPoints₂ (Qb p) W.t, MovesPointTo₃ s id y y
def OpenImageGivesWeights : Prop := ForAllHigherBases fun _ _ _ Z W => (∀ e, Z.H2 e) → Z.HasOpenImage₂ → HasNoFiniteCyclicOrbit Z.j ∧ ∃ x, Z.HasWeightsZeroOne₂ (W.De x)
def HigherBaseNormalForm : Prop := ForAllSurfaceExtensionsOverBase fun p _ _ _ _ _ _ _ _ o w n h s c => ∃ (_ : Fact p.Prime) (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z), (o → ∃ x, Z.ExistsTowerActedOn (W.De x)) ∧ (w → ∃ x, Z.HasWeightsZeroOne₂ (W.De x)) ∧ (n ↔ HasNoFiniteCyclicOrbit Z.j) ∧ (Z.HasNoStableCyclicClass ⊤ → n) ∧ (h → ∀ e, Z.H2 e) ∧ (s → Z.HasOpenImage₂) ∧ (IsCompleteCurveGroup₂ p W.π → c)
def OfM : Prop := (SmallSetProperties → SeparatelyRationalIsRational ∧ GenericSequenceInNonSmallSet) ∧ (SmallSetProperties → SeparatelyRationalIsRational → RLD) ∧ (RationalPointProperties → SumsOverLinePoints) ∧ (SmallSetProperties → RationalPointProperties → SpanOffSmallSet ∧ (RLD → SumsOverLinePoints → AlgebraicOfAlgebraicOnLines) ∧ (AlgebraicOfAlgebraicOnLines → PointConnectedness) ∧ (GenericSequenceInNonSmallSet → SpanOffSmallSet → GenericPointStatement)) ∧ (RationalPointProperties → PointConnectedness → LineChainsDenseConjugates) ∧ (RationalPointProperties → DecompositionGroupConj ∧ LineField₂ ∧ HigherBaseNormalForm) ∧
  (RationalPointProperties → DecompositionGroupConj → CommonOpenPartGerm → LineField₂ → RestrictionToLine₂) ∧ (RationalPointProperties → DecompositionGroupConj → PointConnectedness → RestrictionToLine₂ → WeightsSpreadOverPoints) ∧ (SmallSetProperties → RationalPointProperties → DecompositionGroupConj → RestrictionToLine₂ → RelationsAlgebraicOnCurve → FiniteQuotientEquivariance → AlgebraicOfAlgebraicOnLines → GenericPointStatement → ConclusionForAnySetOfPoints → HigherBaseCore) ∧ (RationalPointProperties → DecompositionGroupConj → LineField₂ → LineChainsDenseConjugates → BasePointGroupData) ∧
  (SurfaceGroupOuterActions.SenTheoryOnInertia → SurfaceGroupOuterActions.WW → SurfaceGroupOuterActions.NoFixedCyclicClass → BasePointGroupData → OpenImageGivesWeights) ∧ (DecompositionGroupConj → WeightsSpreadOverPoints → HigherBaseCore → HigherBaseNormalForm → OneFibreAnyDimensionCriterion ∧ SurfaceActionLimitTower.WeightsZeroOneNoFiniteOrbitCriterion ∧ (OpenImageGivesWeights → SurfaceActionLimitTower.DL))
end ProPGrothendieck.SurfaceActionLimitTower.M
