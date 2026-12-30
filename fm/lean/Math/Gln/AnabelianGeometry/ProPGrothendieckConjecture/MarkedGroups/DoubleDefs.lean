import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp Dbl)
structure MarkedGroupWithDouble (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  (g n : ℕ)
  (a b : Fin g → Q)
  x : Fin (n + 1) → Q
  u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q
  Y : ClosedProPSurfaceGroup p
  (i i' : Q →* Y.Q)
  r : Y.Q →* Q
  t : Fin (n + 1) → Y.Q
  o : Fin (n + 1)
  pro : ProP p Q
  mk' : MarkSys p a b x
  lop : ∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c
  dbl : Dbl p x (tp Y.a) (tp Y.b) i i' r t o
  one : n = 0 → ∀ l l', SecondMomentDistributions.IsHom p ⊤ l → SecondMomentDistributions.IsHom p ⊤ l' → (∀ z, l (i' z) = 0) → SecondMomentModules.om p (tp Y.a) (tp Y.b) l l' = ∑ k, (l (i (a k)) * l' (i (b k)) - l (i (b k)) * l' (i (a k)))
attribute [instance] MarkedGroupWithDouble.q1 MarkedGroupWithDouble.q2 MarkedGroupWithDouble.q3 MarkedGroupWithDouble.q4 MarkedGroupWithDouble.q5 MarkedGroupWithDouble.q6
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
def MarkedGroupWithDouble.RaisesMarksToPower (k : MulAut M.Q) (v : ℤ_[p]ˣ) (τ : Fin (M.n + 1) → M.Q) : Prop := Continuous k ∧ ∀ c, k (M.x c) = τ c * M.u c (.ofAdd v) * (τ c)⁻¹
def MarkedGroupWithDouble.IsDoubleOfAut (k : MulAut M.Q) (v : ℤ_[p]ˣ) (φ : MulAut M.Y.Q) : Prop := Continuous φ ∧ ∃ τ s, M.RaisesMarksToPower k v τ ∧ s = M.i (τ M.o) * (M.i' (τ M.o))⁻¹ ∧
  (∀ z, φ (M.i z) = M.i (k z) ∧ φ (M.i' z) = s * M.i' (k z) * s⁻¹) ∧ ∀ c, φ (M.t c) = M.i (τ c) * M.t c * (M.i' (τ c))⁻¹ * s⁻¹
variable {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] (j : M.Q →* E) (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ) (j' : M.Y.Q →* E') (κ' : E' →* MulAut M.Y.Q) (m : E →* E')
def MarkedGroupWithDouble.IsDoubleOfExtension : Prop := Continuous j ∧ Function.Injective j ∧ Continuous m ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ m.comp j = j'.comp M.i ∧ (∀ e, M.IsDoubleOfAut (κ e) (χ e) (κ' (m e))) ∧
  (∀ z, ∃ d e, z = j' d * m e) ∧ j'.range.comap m = j.range
variable (r : E → padicAbsGaloisGroup p) {ι : Type} [Fintype ι] (ρ : E → Matrix ι ι ℚ_[p])
def HasHodgeTateWeightsZeroOne₂ : Prop := ∀ v, v ∈ Submodule.span ℂ_[p] {w : ι → ℂ_[p] | ∃ k ≤ 1, ∀ᶠ e in 𝓝 (1 : E), zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ k • bc (ρ e) *ᵥ (fun i => r e • w i) = w}
end
def ForallActionWithDouble (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Z : Ac M.Y) (E : Type) [Group E] [TopologicalSpace E], (M.Q →* E) → (E →* MulAut M.Q) → (E →* Z.E) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Z : Ac M.Y) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ (m : E →* Z.E),
    M.IsDoubleOfExtension j κ (fun e => padicCyclotomicChar (Z.pr (m e))) Z.j Z.κ m → T p M Z E j κ m
def DoubleExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g n (a b : Fin g → Q) (x : Fin (n + 1) → Q),
  p ≠ 2 → ProP p Q → MarkSys p a b x → ∃ (Y : ClosedProPSurfaceGroup p) (i i' : Q →* Y.Q) (r : _) (t : _) (o : _), Dbl p x (tp Y.a) (tp Y.b) i i' r t o ∧ (n = 0 → ∀ l l', SecondMomentDistributions.IsHom p ⊤ l → SecondMomentDistributions.IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
    SecondMomentModules.om p (tp Y.a) (tp Y.b) l l' = ∑ k, (l (i (a k)) * l' (i (b k)) - l (i (b k)) * l' (i (a k))))
def DoubleOfMapProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p), (∀ q, M.IsDoubleOfAut (MulAut.conj q) 1 (MulAut.conj (M.i q))) ∧ ∀ k v, (∀ τ, M.RaisesMarksToPower k v τ → (∃! φ, M.IsDoubleOfAut k v φ) ∧ ∀ v' τ', M.RaisesMarksToPower k v' τ' → v' = v) ∧ ∀ φ, M.IsDoubleOfAut k v φ →
  NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp M.Y.a) (tp M.Y.b) φ v ∧ M.IsDoubleOfAut k⁻¹ v⁻¹ φ⁻¹ ∧ (∀ k' v' φ', M.IsDoubleOfAut k' v' φ' → M.IsDoubleOfAut (k * k') (v * v') (φ * φ')) ∧ (∀ d, φ = MulAut.conj d → ∃ q, d = M.i q ∧ k = MulAut.conj q) ∧
  ∀ τ s, M.RaisesMarksToPower k v τ → s = M.i (τ M.o) * (M.i' (τ M.o))⁻¹ → (∀ z, φ (M.i' z) = s * M.i' (k z) * s⁻¹) ∧ ∀ c, φ (M.t c) = M.i (τ c) * M.t c * (M.i' (τ c))⁻¹ * s⁻¹
def DoubleOfExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E Γ : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ] (j : M.Q →* E) (κ : E →* MulAut M.Q) (π : E →* Γ) (χ : E → ℤ_[p]ˣ), Continuous j → Function.Injective j → Continuous π → π.ker = j.range →
  (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) → ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (j' : M.Y.Q →* E') (κ' : _) (π' : E' →* Γ) (m : _), M.IsDoubleOfExtension j κ χ j' κ' m ∧ Continuous j' ∧ Function.Injective j' ∧ Continuous π' ∧ π'.ker = j'.range ∧
      π'.comp m = π ∧ ∀ e q, j' (κ' e q) = e * j' q * e⁻¹
def P0 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → isBasePointData (.id (padicAbsGaloisGroup p)) ⊤ (· = 1)
def SelfDualExtensionByTrivialPart : Prop := ∀ (p : ℕ) [Fact p.Prime] (E ι ι' I : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (r : E →* padicAbsGaloisGroup p)
  (ρ : E →* Matrix ι ι ℚ_[p]) (ρ' : E →* Matrix ι' ι' ℚ_[p]) (A : I → Matrix ι' ι ℚ_[p]) (J : Matrix ι ι ℚ_[p]), p ≠ 2 → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → Continuous ρ → Continuous ρ' →
  (∀ e, r e = 1 → ρ e = 1 ∧ ρ' e = 1) → (∀ k e, A k * ρ e = ρ' e * A k) → (∀ v, (∀ k, A k *ᵥ v = 0) → ∀ e, ρ e *ᵥ v = v) → J.det ≠ 0 →
  (∀ e, ((padicCyclotomicChar (r e) : ℤ_[p]) : ℚ_[p]) • ((ρ e)ᵀ * J * ρ e) = J) → HasHodgeTateWeightsZeroOne₂ r ρ' → HasHodgeTateWeightsZeroOne₂ r ρ
def DoubleActsTriviallyOnLevelGraph : Prop := ForallActionWithDouble fun _ _ M Z E _ _ _ κ m => ∀ O : OpenNormalSubgroup M.Y.Q, ∃ U : OpenSubgroup E, IsOpen {z | ∃ d ∈ O, ∃ e ∈ U, z = Z.j d * m e} ∧ ∀ e ∈ U,
  (∀ q, κ e = MulAut.conj q → M.i q ∈ O ∧ M.i' q ∈ O) ∧ (∃ s ∈ O, ∀ z, Z.κ (m e) (M.i' z) = s * M.i' (κ e z) * s⁻¹) ∧
  ∀ N : Subgroup M.Y.Q, N.Normal → IsClosed (N : Set M.Y.Q) → (∀ z, M.i z ∈ O → M.i' z ∈ O → M.i z ∈ N ∧ M.i' z ∈ N) → ∀ d, d⁻¹ * Z.κ (m e) d ∈ N
def WeightsOfDouble : Prop := ForallActionWithDouble fun p _ _ Z _ _ _ _ κ m => (∀ e, Z.H2 e) ∧ ∀ A, Z.Lo A → (HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' A) ↔ Z.HasWeightsZeroOne₂ A)
def PointWithGlobalFiniteOrbits : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun _ _ _ Z W => (∀ x, Z.HasWeightsZeroOne₂ (W.De x)) → (∀ e, Z.H2 e) → ∃ x, ∀ z, MaxCyc z → NodalFibres.PreservesCyclicConjugacyNearOne Z (W.De x) z → NodalFibres.PreservesCyclicConjugacyNearOne Z ⊤ z
def LC : Prop := SurfaceGroupOuterActions.K.A4 fun p _ _ E _ _ _ _ _ _ _ _ _ x _ r κ => (∀ y, MaxCyc y → y ∉ Cusp x → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)) →
  ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ c = κ e
def FibreIsMarkedCurve {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} {Z : Ac M.Y} {E : Type} (κ : E → MulAut M.Q) (m : E → Z.E) (A : Subgroup Z.E) : Prop := ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
  SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (In M.x) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, m e ∈ A ∧ ⇑σ = Z.pr (m e) ∧ c = κ e
def ExistsCurveFibreOfWeights : Prop := ForallActionWithDouble fun p _ M Z _ _ _ j κ m => ∀ W : HigherBaseExtension Z, (∃ x, HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' W.De x)) → NoFiniteOrbitOffMarks M.x j → ∃ x, FibreIsMarkedCurve κ m (W.De x)
def ClosedGroupLawOverCoverings : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ _ W => ∀ [CharZero W.Ω] (x : RationalPoints₂ (Qb p) W.t), IsSubPadic p W.F ∧ TowerLevels₃.Law p ℚ_[p] {s : W.Ω ≃ₐ[W.F] W.Ω | ∃ y : RationalPoints₂ (Qb p) W.t, MovesPointTo₃ s id y y}
  fun s (σ : Qb p → Qb p) => MovesPointTo₃ s σ x x ∧ ∀ c, s (algebraMap _ _ c) = algebraMap _ _ (σ c)
def GeometricOfCurveFibre : Prop := ForallActionWithDouble fun p _ M Z _ _ _ j κ m => ∀ (W : HigherBaseExtension Z) x, FibreIsMarkedCurve κ m (W.De x) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In M.x) j (W.π.comp m)
def MarkedNormalForm : Prop := ForallMarkedExtensionOverPadicField fun p _ _ _ w f s c => ∃ (_ : Fact p.Prime) (M : MarkedGroupWithDouble p) (Z : Ac M.Y) (W : HigherBaseExtension Z) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
  (j : _) (κ : _) (m : E →* Z.E), M.IsDoubleOfExtension j κ (fun e => padicCyclotomicChar (Z.pr (m e))) Z.j Z.κ m ∧ (w ↔ ∃ x, HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' W.De x)) ∧ (f ↔ NoFiniteOrbitOffMarks M.x j) ∧
    (s ↔ MovesEnough p M.a M.b M.x ((κ ·) '' {e | Z.pr (m e) = 1})) ∧ (c ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In M.x) j (W.π.comp m))
def OfD : Prop := (DoubleOfMapProperties → DoubleOfExtension ∧ DoubleActsTriviallyOnLevelGraph) ∧ (P0 → SelfDualExtensionByTrivialPart) ∧ (DoubleOfMapProperties → SelfDualExtensionByTrivialPart → DoubleActsTriviallyOnLevelGraph → WeightsOfDouble) ∧ (DoubleOfMapProperties → WeightsOfDouble → PointWithGlobalFiniteOrbits → LC → ExistsCurveFibreOfWeights) ∧ (DoubleOfMapProperties → ClosedGroupLawOverCoverings → GeometricOfCurveFibre) ∧ (DoubleExists → DoubleOfMapProperties → DoubleOfExtension → MarkedNormalForm) ∧ (MarkedNormalForm → ExistsCurveFibreOfWeights → GeometricOfCurveFibre → CurveOfWeightsNoFiniteOrbit)
end ProPGrothendieck.MarkedSurfaceGroups
