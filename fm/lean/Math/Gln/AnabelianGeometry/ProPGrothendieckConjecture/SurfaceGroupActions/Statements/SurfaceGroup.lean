import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.AllFibresCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HiggsField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Alternatives

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
structure ClosedProPSurfaceGroup (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  g : ℕ
  (a b : Fin g → Q)
  odd : p ≠ 2
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : IsProPSurfaceGroup p a b
attribute [instance] ClosedProPSurfaceGroup.q1 ClosedProPSurfaceGroup.q2 ClosedProPSurfaceGroup.q3 ClosedProPSurfaceGroup.q4 ClosedProPSurfaceGroup.q5 ClosedProPSurfaceGroup.q6
structure Ac {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) where
  E : Type
  [e1 : Group E] [e2 : TopologicalSpace E] [e3 : IsTopologicalGroup E] [e4 : CompactSpace E] [e5 : T2Space E] [e6 : TotallyDisconnectedSpace E]
  j : Y.Q →* E
  κ : E →* MulAut Y.Q
  pr : E →* padicAbsGaloisGroup p
  con : Continuous j ∧ Function.Injective j ∧ Continuous pr
  inn : ∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ pr (j q) = 1
attribute [instance] Ac.e1 Ac.e2 Ac.e3 Ac.e4 Ac.e5 Ac.e6
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) {h : ℕ}
def ClosedProPSurfaceGroup.IsSurfaceSystemOf (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) (x : Ix h → Y.Q) : Prop := IsOpen (O : Set Y.Q) ∧ ∃ z : Ix h → O, (∀ i, x i = z i) ∧ IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)
def Ac.HoldsNearOne (R : Z.E → Prop) : Prop := ∃ U : OpenSubgroup Z.E, ∀ e ∈ A, e ∈ U → R e
def Ac.Lo : Prop := IsClosed (A : Set Z.E) ∧ Z.j.range ≤ A ∧ IsOpen (A.map Z.pr : Set (padicAbsGaloisGroup p)) ∧ ∀ e ∈ A, Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q
def Ac.IsExactOpenImage : Prop := Z.pr.ker = Z.j.range ∧ IsOpen (Z.pr.range : Set (padicAbsGaloisGroup p))
def Ac.IsDominatedByAction (Z' : Ac Y) (A' : Subgroup Z'.E) : Prop := (∀ e ∈ A, ∃ e' ∈ A', Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e) ∧
  ∀ U : OpenSubgroup Z'.E, Z.HoldsNearOne A fun e => ∃ e' ∈ A', e' ∈ U ∧ Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e
def Ac.WeightHomSpan₂ (O : Subgroup Y.Q) (k : ℕ) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := Submodule.span _ {l | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧
  Z.HoldsNearOne A fun e => ∀ u ∈ O, Z.κ e u ∈ O ∧ l (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • l u}
def Ac.HasWeightsZeroOneOn (O : Subgroup Y.Q) : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1
def Ac.HasWeightsZeroOne₂ : Prop := ∀ O : OpenSubgroup Y.Q, Z.HasWeightsZeroOneOn A O
def Ac.H2 (e : Z.E) : Prop := ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ)
def Ac.HasNoStableCyclicClass : Prop := ∀ x : Y.Q, x ≠ 1 → ¬ Z.HoldsNearOne A fun e => ∃ q, Z.κ e x ∈ Cyc (q * x * q⁻¹)
def Ac.W0 [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (O : Subgroup Y.Q) (x : Ix h → Y.Q) (ζ : Ix h → SeriesGrowthTranscendence.Ab) : Submodule ℂ_[p] (Ix h → ℂ_[p]) :=
  Submodule.span _ {w | ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = algebraMap SeriesGrowthTranscendence.Ab _ ∘ ζ ∧ c ∘ x = w ∧ ∃ N : OpenSubgroup Y.Q, c ∈ Z.WeightHomSpan₂ A N 0}
def Ac.ActsOnTowerNearOne (T : BranchedGaloisCover (Qb p) Y.Q) : Prop := T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, Z.HoldsNearOne A fun e => ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) B
def Ac.ExistsTowerActedOn : Prop := ∃ T, Z.ActsOnTowerNearOne A T
def Ac.IsVertexArithmeticGroupNearOne (S : NodalCurveWithGroup p Y.Q Y.g) : Prop := ∀ v (U : OpenSubgroup Z.E), ∃ T : Set S.X.Ω, T.Finite ∧ ∀ s ∈ S.X.PointwiseFixingSubgroup T, ∃ e ∈ A, e ∈ U ∧ Z.pr e = S.X.res s ∧
  ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M v), s * γ * s⁻¹ ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v (s * γ * s⁻¹) = Z.κ e (S.π v γ)
def Ac.IsBoundedFibreOverLine (X : ClosedCurveField p) (t : X.Ω) (S : NodalCurveWithGroup p Y.Q Y.g) : Prop := (⟨S.X, S.t⟩ : Σ X : ClosedCurveField p, X.Ω) = ⟨X, t⟩ ∧ Z.IsVertexArithmeticGroupNearOne A S ∧
  S.r ≤ 20 * Y.g ∧ S.k ≤ 20 * Y.g ∧ S.B.ncard ≤ 20 * Y.g ∧ ∀ v, relfinrank (Qb p)⟮S.t⟯ (S.M v) ≤ 20 * Y.g
structure UnramifiedBaseExtension where
  X : ClosedCurveField p
  S : Set X.Ω
  π : Z.E →* X.Au
  D : Set (ValuationSubring (adjoin (Qb p) S))
  P : Set X.ValuationRings
  fin : S.Finite ∧ D.Finite ∧ adjoin (Qb p) S ≠ ⊥
  rng : π.range = X.PointwiseFixingSubgroup S ∧ π.ker = Z.j.range ∧ Z.pr = X.res.comp π
  con : ∀ z, IsOpen {e | π e z = z}
  plc : ∀ V, (V ∈ P ↔ IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap _ _) ∉ D) ∧ (V ∈ P → ∀ e, π e • V ∈ P)
  unr : ∀ V ∈ P, ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ Z.κ e = 1
variable {Z} (W : UnramifiedBaseExtension Z)
def UnramifiedBaseExtension.De (V : W.X.ValuationRings) : Subgroup Z.E := (MulAction.stabilizer W.X.Au V).comap W.π
def UnramifiedBaseExtension.HasPlacesWithSmallValues (R : W.X.ValuationRings → Prop) : Prop := ∀ f ∈ adjoin ℚ_[p] W.S, Transcendental (Qb p) f → ∀ ε > 0, ∃ V ∈ W.P, R V ∧ f ∈ V ∧ ‖W.X.ev V f‖ < ε
def UnramifiedBaseExtension.IsHomActionMatrix (O : Subgroup Y.Q) (x : Ix h → Y.Q) (U : OpenSubgroup Z.E) (T : Set W.X.Ω) (ρ : W.X.Au → Matrix (Fin (h + h)) (Fin (h + h)) ℤ_[p]) : Prop :=
  W.X.IsFixingGroupRep T ρ ∧ W.S ⊆ T ∧ U.toSubgroup.map W.π = W.X.PointwiseFixingSubgroup T ∧ U.toSubgroup.comap Z.j = O ∧ (∀ V ∈ W.P, ∀ s ∈ W.X.PointwiseFixingSubgroup (W.S ∪ W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup T ∧ ρ s = 1) ∧
  ∀ e ∈ U, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ i, l (Z.κ e⁻¹ (x i)) = ∑ k, zC p (ρ (W.π e) (finSumFinEquiv i) (finSumFinEquiv k)) * l (x k)
end
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (L : IntermediateField (Qb p) X.Ω) {D E J : Type} [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
def IsMarkedCurve₂ (π : (X.Ω ≃ₐ[L] X.Ω) →* D) (b : J → Place (Qb p) L) (P : J → X.ValuationRings) (w : J → D) : Prop := Function.Injective b ∧ (∃ S, (∀ V, V ∈ S ↔ ∃ c, b c = V) ∧ CurveSurfaceGroup.Grp p S π) ∧
  ∀ c, (P c).comap (algebraMap L _) = (b c).1 ∧ ∀ γ, CurveSurfaceGroup.NuO p X.ζ (b c) (P c) γ → π γ = w c
def IsMovedInto (C : MarkedGraphOfGroups.Cv p D E J) (μ : C.M ≃ₐ[Qb p] L) (Θ : AlgebraicClosure C.M ≃+* X.Ω) (π : (X.Ω ≃ₐ[L] X.Ω) →* D) : Prop :=
  (∀ z, Θ (algebraMap _ _ z) = μ z) ∧ ∀ (γ : ClassGroupPTorsion.GaM C.M) γ', (∀ z, γ' (Θ z) = Θ (γ z)) → π γ' = C.π γ
def IsLocallyEquivariantOverGalois (π : X.Au → D) (ι : D →* E) (pr : E →* padicAbsGaloisGroup p) : Prop := ∀ U : OpenSubgroup E, ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ∃ e ∈ U, pr e = X.res s ∧
  ∀ γ ∈ X.PointwiseFixingSubgroup L, s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup L ∧ ι (π (s * γ * s⁻¹)) = e * ι (π γ) * e⁻¹
structure IsVertexCurve (t : X.Ω) (B : Set (Qb p)) (π : X.Au → D) (g : ℕ) (P : J → X.ValuationRings) (e : J → ℕ) (w : J → D) : Prop where
  curveCondition : t ∈ L ∧ IsFunctionFieldOfGenus (Qb p) L g
  mul : ∀ s ∈ X.PointwiseFixingSubgroup L, ∀ s' ∈ X.PointwiseFixingSubgroup L, π (s * s') = π s * π s'
  con : ∀ N : OpenSubgroup D, ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ L), π s ∈ N
  ont : ∀ d, ∃ s ∈ X.PointwiseFixingSubgroup L, π s = d
  et : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup L
  ker : ∀ s : X.PointwiseFixingSubgroup L, π s = 1 ↔ ∀ N : Subgroup (X.PointwiseFixingSubgroup L), N.Normal → (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∃ j, N.index = p ^ j) →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ b, ∀ s ∈ X.PointwiseFixingSubgroup L, s • P b ≠ V) → ∀ s : X.PointwiseFixingSubgroup L, s.1 • V = V → s ∈ N) → s ∈ N
  sep : ∀ b b', ∀ s ∈ X.PointwiseFixingSubgroup L, s • P b = P b' → b = b'
  marking₂ : ∀ b, P b ∈ X.PP t B ∧ (∀ u, IsUniformiserIn X L (P b) u → (P b).valuation (t - X.c (X.ev (P b) t)) = (P b).valuation u ^ e b) ∧ ∀ s, IsCanonicalInertiaGenerator X L (P b) s → π s = w b
end
def AA (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Subgroup Z.E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y Z A, Z.Lo A → T p Y Z A
def ForAllExactActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), (Y.Q ≃* Z.pr.rangeRestrict.ker) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] Y (Z : Ac Y) (φ : Y.Q ≃* Z.pr.rangeRestrict.ker), Z.IsExactOpenImage → (∀ q, (φ q : Z.E) = Z.j q) → T p Y Z φ
def ForAllUnramifiedBaseExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), UnramifiedBaseExtension Z → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y Z W, T p Y Z W
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (_ : ClosedCurveField p) (D E J : Type) [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E], MarkedGraphOfGroups.Cv p D E J → (D →* E) → (E →* padicAbsGaloisGroup p) → (J → D) → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (D E J : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Finite J] (C : MarkedGraphOfGroups.Cv p D E J) ι pr (y : J → Multiplicative ℤ_[p] →* D) u g,
    (∀ c, Continuous (y c)) → IsOpen (pr.range : Set (padicAbsGaloisGroup p)) → C.IsCurveGaloisGroup X.ζ ι pr (fun c => y c (.ofAdd 1)) u g → T p X D E J C ι pr (fun c => y c (.ofAdd u)) g
def ForAllBaseExtensionNormalForms (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : UnramifiedBaseExtension Z), Subgroup Z.E → (_ _ : W.X.ValuationRings → Prop) → (_ _ _ _ _ : Prop) → Prop) : Prop := ForAllUnramifiedBaseExtensions fun p _ Y Z W =>
  ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K W.X.Ω] [IsScalarTower ℚ_[p] K W.X.Ω] (F : IntermediateField K W.X.Ω) D
    (π : Z.E →* (W.X.Ω ≃ₐ[F] W.X.Ω)), Cv F D → Continuous π → Function.Surjective π → (∀ e z, π e z = W.π e z) → (∀ V, V ∈ W.P ↔ SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V) → F.restrictScalars ℚ_[p] = adjoin ℚ_[p] W.S →
    (∀ (c : algebraicClosure K W.X.Ω) a, c = W.X.c a → spectralNorm K _ c = ‖a‖) →
    T p Y Z W ((ProPGrothendieck.Ge F).comap π) (SurfaceActionLimitTower.FibreIsCompleteCurve p Z.j π) (SurfaceActionLimitTower.IsHodgeTateWeightsZeroOne p Z.j π) (SurfaceActionLimitTower.CurveFibrePointsDense p D Z.j π) (SurfaceActionLimitTower.HasNoFiniteCyclicOrbit Z.j) (SurfaceActionLimitTower.ActsOnSecondHomologyByCharacter p Z.j π Y.a Y.b) (SurfaceActionLimitTower.HasOpenSymplecticImage p Z.j π Y.a Y.b) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def SystemsCocyclesSecondHomology : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q), (IsOpen (O : Set Y.Q) → ∃ (h : ℕ) (x : Ix h → _), Y.IsSurfaceSystemOf O x) ∧ ∀ h (x : Ix h → _), Y.IsSurfaceSystemOf O x → h = O.index * (Y.g - 1) + 1 ∧
  (∀ (ζ : Ix h → ℂ_[p]) m, (∀ i, ζ i ^ p ^ m = 1) → ∀ w, sy (ζ - 1) w = 0 ↔ ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = ζ ∧ c ∘ x = w) ∧
  (∀ ψ c ψ' c' : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c' → ψ ∘ x = ψ' ∘ x → Set.EqOn ψ ψ' O ∧ (c ∘ x = c' ∘ x → Set.EqOn c c' O)) ∧
  (∀ u ∈ O, ∃ n : Ix h → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i))
def SystemActionOnSecondHomology : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) h (x : Ix h → _), Y.IsSurfaceSystemOf O x → (∀ q, ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (MulAut.conj q) 1) ∧
  ∀ (κ : MulAut Y.Q) u, Continuous κ → (∀ v, κ v ∈ O ↔ v ∈ O) → ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ u → ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → sy (l ∘ κ ∘ x) (m ∘ κ ∘ x) = zC p u * sy (l ∘ x) (m ∘ x)
def WeightSpaceProperties : Prop := AA fun p _ Y Z A => (∀ c : ℂ_[p], (Z.HoldsNearOne A fun e => ∀ u, u = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) → Z.pr e • c = u * c) → c = 0) ∧ ∀ O : OpenSubgroup Y.Q,
  (∀ l ∈ Z.WeightHomSpan₂ A O 0 ⊓ Z.WeightHomSpan₂ A O 1, Set.EqOn l 0 O) ∧ (∀ k l, Set.EqOn l 0 O → l ∈ Z.WeightHomSpan₂ A O k) ∧ (∀ N : OpenSubgroup Y.Q, N ≤ O → ∀ k, Z.WeightHomSpan₂ A O k ≤ Z.WeightHomSpan₂ A N k) ∧
  ∀ e k, ∀ l ∈ Z.WeightHomSpan₂ A O k, (fun u => Z.pr e • l (Z.κ e⁻¹ u)) ∈ Z.WeightHomSpan₂ (A.map (MulAut.conj e).toMonoidHom) (O.toSubgroup.map (Z.κ e).toMonoidHom) k
def ExactQuotientAction : Prop := AA fun _ _ Y Z A => ∃ Z' : Ac Y, Z'.IsExactOpenImage ∧ Z.IsDominatedByAction A Z' ⊤ ∧ Z'.IsDominatedByAction ⊤ Z A
def ExtensionDictionary : Prop := ForAllExactActions fun p _ Y Z φ => Continuous φ ∧ Continuous φ.symm ∧ ProP p Z.pr.rangeRestrict.ker ∧ SurfSys p ⊤ Y.g (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) ∧ (Z.HasWeightsZeroOne₂ ⊤ ↔ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p Z.pr.rangeRestrict) ∧
  (∀ e, Z.H2 e ↔ ActsOnSecondHomologyBy p (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE Z.pr.rangeRestrict e))
def NoStableClassDictionary : Prop := ForAllExactActions fun p _ _ Z _ => Z.HasNoStableCyclicClass ⊤ ↔ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p Z.pr.rangeRestrict (nl _)
def TowerActionIsCurve : Prop := ForAllExactActions fun p _ Y Z _ => ∀ T, Z.ActsOnTowerNearOne ⊤ T → (∀ e, ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅) → CrossedProductExtension.IsCurveE p Z.pr.rangeRestrict.ker.subtype Z.pr.rangeRestrict (nl _) Y.g
def CurveFibreWeights : Prop := AA fun _ _ _ Z A => Z.ExistsTowerActedOn A → Z.HasWeightsZeroOne₂ A ∧ Z.HasNoStableCyclicClass A ∧ ∀ e ∈ A, Z.H2 e
def SmallDegreeCoordinate : Prop := ∀ (k M : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] (g : ℕ) (S : Set (Place k M)), IsFunctionFieldOfGenus k M g → S.Finite → ∃ (t : M) (B : Finset k),
  Transcendental k t ∧ Module.finrank k⟮t⟯ M ≤ g + 1 ∧ B.card ≤ 4 * g ∧ (∀ V ∈ S, t ∈ V.1) ∧ ∀ (V : Place k M), ∀ a ∉ B, V.1.valuation (t - algebraMap k M a) < 1 → IsUnif V (t - algebraMap k M a)
def CurveGroupComparison : Prop := ForAllClosedCurveFields fun p _ X => ∀ (L : IntermediateField (Qb p) X.Ω) n, IsFunctionFieldOfGenus (Qb p) L n → Algebra.IsAlgebraic L X.Ω ∧ ∃ ψ : (X.Ω ≃ₐ[L] X.Ω) ≃* X.PointwiseFixingSubgroup L, (∀ γ z, (ψ γ).1 z = γ z) ∧
  (∀ N : Subgroup (X.PointwiseFixingSubgroup L), IsOpen (ψ ⁻¹' N) ↔ ∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) ∧ ∀ V : X.ValuationRings, (IsPlaceTrivialOnConstants ℚ_[p] V ↔ ∃ b : Place (Qb p) L, V.comap (algebraMap L _) = b.1) ∧
  ∀ b : Place (Qb p) L, V.comap (algebraMap L _) = b.1 → (∃ u, IsUnif b u) ∧ (∀ u : L, IsUniformiserIn X L V u ↔ IsUnif b u) ∧ (∀ γ, IsCanonicalInertiaGenerator X L V (ψ γ) ↔ CurveSurfaceGroup.NuO p X.ζ b V γ) ∧
    (∀ V' : X.ValuationRings, V'.comap (algebraMap L _) = b.1 ↔ ∃ s ∈ X.PointwiseFixingSubgroup L, s • V = V') ∧ (∀ f ∈ L, f ≠ 0 → f ∈ V → ∃ e : ℕ, ∀ u, IsUniformiserIn X L V u → V.valuation f = V.valuation u ^ e) ∧
    ∀ u, IsUniformiserIn X L V u → ∀ s ∈ X.PointwiseFixingSubgroup (insert u X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup L
def M1 : Prop := AV fun p _ X _ _ _ _ _ _ _ C _ _ w _ => ∀ (t₀ : C.M) (t : X.Ω), Transcendental (Qb p) t₀ → Transcendental (Qb p) t →
  ∃ L μ Θ π b P, IsMovedInto X L C μ Θ π ∧ μ t₀ = t ∧ (∀ c z, μ z ∈ (b c).1 ↔ z ∈ (C.b c).1) ∧ IsMarkedCurve₂ X L π b P w
def M2 : Prop := AV fun _ _ X _ _ _ _ _ _ _ C ι pr _ _ => ∀ L μ Θ π (π' : X.Au → _), IsMovedInto X L C μ Θ π → (∀ γ s, (∀ z, s z = γ z) → π' s = π γ) → IsLocallyEquivariantOverGalois X L π' ι pr
def VertexCurveExists : Prop := AV fun p _ X _ _ J _ _ _ _ _ ι pr w g => p ≠ 2 → ∀ t, Transcendental (Qb p) t → ∃ L π P e, ∃ B : Finset (Qb p), B.card ≤ 4 * g + Nat.card J ∧
  relfinrank (Qb p)⟮t⟯ L ≤ g + 1 ∧ IsLocallyEquivariantOverGalois X L π ι pr ∧ ∀ B' ⊇ (B : Set (Qb p)), IsVertexCurve X L t B' π g P e w
def SU : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] k (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k 0),
  ProP p F → G.Str p (nl F) → G.Pres p → ∀ σ : Fin k → F → ZMod p, (∀ i, IsLocallyConstant (σ i)) → (∀ i f, σ i (f * G.c i) = σ i f) → ∃ φ : Fin (G.r + 1) → F → ZMod p,
    (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v f, ∀ d ∈ G.D v, φ v (f * d) = φ v f) ∧ ∀ i f, φ (G.vo i) (f * G.t i) - φ (G.vt i) f = σ i f
def SmoothFibreOfCurve : Prop := ForAllExactActions fun p _ Y Z _ => CrossedProductExtension.IsCurveE p Z.pr.rangeRestrict.ker.subtype Z.pr.rangeRestrict (nl _) Y.g → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S ∧ S.k = 0
def FibreOfStableClass : Prop := ForAllExactActions fun p _ _ Z _ => Z.HasWeightsZeroOne₂ ⊤ → (∀ e, Z.H2 e) → ¬ Z.HasNoStableCyclicClass ⊤ → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S
def FibreOfWeightsZeroOne : Prop := AA fun p _ _ Z A => Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine A X t S ∧ (Z.HasNoStableCyclicClass A → S.k = 0)
def EigenspacesIsotropicComplement : Prop := ∀ (C : Type) [Field C] [CharZero C] h (γ : Module.End C (Ix h → C)) (n : ℕ) (z : C) (U W : Submodule C (Ix h → C)), n ≠ 0 → γ ^ n = 1 → z ^ n = 1 → (∀ a b, sy (γ a) (γ b) = sy a b) →
  U ⊔ W = ⊤ → U.map γ ≤ U → W.map γ ≤ W → (∀ a ∈ W, ∀ b ∈ W, sy a b = 0) →
  Module.finrank C (γ.eigenspace z) ≤ Module.finrank C (U ⊓ γ.eigenspace z : Submodule C _) + Module.finrank C (U ⊓ γ.eigenspace z⁻¹ : Submodule C _)
def WeightSpaceDimension : Prop := AA fun p _ Y Z A => ∀ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] O h (x : Ix h → _), Y.IsSurfaceSystemOf O x → Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → Dim p (Z.W0 A O x) ∧ h ≤ Module.finrank ℂ_[p] (Z.W0 A O x 1) ∧
  ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (l ∘ x ∈ Z.W0 A O x 1 ↔ l ∈ Z.WeightHomSpan₂ A O 0)
def CornerGermSemilinear : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (S : NodalCurveWithGroup p Y.Q Y.g) (O : OpenSubgroup Y.Q) ψ c f v, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → ∀ V ∈ S.X.PP S.t S.Bᶜ, ∀ (s : S.X.Au) (T : Set S.X.Ω) ψ' c', s S.t = S.t → T.Finite →
  (∀ γ ∈ S.X.PointwiseFixingSubgroup (T ∪ S.X.ConstantField₃), ψ' (s * γ * s⁻¹) = S.X.res s • ψ (f * S.π v γ * f⁻¹) ∧ c' (s * γ * s⁻¹) = S.X.res s • c (f * S.π v γ * f⁻¹)) →
  zC p (S.X.χ s) * cr S.X S.t ψ' c' (s • V) = S.X.res s • S.cv ψ c f v V
def CornerKernelWeightZero : Prop := AA fun p _ Y Z A => ∀ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] O h (x : Ix h → _) S, Y.IsSurfaceSystemOf O x → Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → Z.IsVertexArithmeticGroupNearOne A S → (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan O x ζ = Z.W0 A O x ζ) ∧ Dim p (S.CocycleValueSpan O x)
def FibreTransport : Prop := AA fun p _ Y Z A => ∀ X t S e, Z.IsBoundedFibreOverLine A X t S → ∃ (s : S.X.Au) (S' : NodalCurveWithGroup p Y.Q Y.g) (i : S.X.Ω ≃ₐ[Qb p] S'.X.Ω) (ν : Fin (S.r + 1) ≃ Fin (S'.r + 1)),
  Z.IsBoundedFibreOverLine (A.map (MulAut.conj e).toMonoidHom) X t S' ∧ S'.k = S.k ∧ S.X.res s = Z.pr e ∧ s S.t = S.t ∧ i S.t = S'.t ∧ S'.B = Z.pr e '' S.B ∧
    (∀ (O : Subgroup Y.Q) G G', (∀ f v, G' (Z.κ e f) (ν v) = i (s (G f v))) → (S'.IsLayerDualisingSection (O.map (Z.κ e).toMonoidHom) G' ↔ S.IsLayerDualisingSection O G)) ∧ ∀ v, (∀ z, i (s z) ∈ S'.M (ν v) ↔ z ∈ S.M v) ∧
    (∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M v), ∀ γ' : S'.X.Au, (∀ z, γ' (i (s z)) = i (s (γ z))) → S'.π (ν v) γ' = Z.κ e (S.π v γ)) ∧ ∀ V V', (∀ z, i (s z) ∈ V' ↔ z ∈ V) → (S'.IsMarkedPlaceAtVertex (ν v) V' ↔ S.IsMarkedPlaceAtVertex v V) ∧
      ∀ (O : OpenSubgroup Y.Q) l f, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → V ∈ S.X.PP S.t S.Bᶜ → zC p (S.X.χ s) * S'.cv 1 (fun u => Z.pr e • l (Z.κ e⁻¹ u)) (Z.κ e f) (ν v) V' = Z.pr e • S.cv 1 l f v V
def ForAllCompleteValueGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (g : ℕ) (_ : NodalCurveWithGroup p Q g) (A : Type) [NormedAddCommGroup A], ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] g (S : NodalCurveWithGroup p Q g) (A : Type) [NormedAddCommGroup A]
    [IsUltrametricDist A] [CompleteSpace A] (M : ℝ), p ≠ 2 → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ a : A, ‖p • a‖ * p ≤ ‖a‖) → 0 ≤ M → T p Q g S A M
def BoundedCochainGluing : Prop := ForAllCompleteValueGroups fun _ _ Q _ _ _ S A _ M => ∀ σ : Fin S.k → Q → A, (∀ i f, ‖σ i f‖ ≤ M) → ∀ R : (Fin (S.r + 1) → Q → A) → Prop, (∀ φ, R φ ↔ (∀ v, Continuous (φ v)) ∧
    (∀ v f, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), φ v (f * S.π v s) = φ v f) ∧ ∀ i f, φ (S.vx (i, false)) (f * S.τ i) - φ (S.vx (i, true)) f = σ i f) →
  (∀ φ, R φ → ∀ v v' f f', ‖φ v f - φ v' f'‖ ≤ M) ∧ ((∀ i, Continuous (σ i)) → (∀ i f a, σ i (f * S.y (i, true) a) = σ i f) → ∃ φ, R φ)
def LayerMayerVietoris : Prop := ForAllCompleteValueGroups fun _ _ Q _ _ _ S A _ M => ∀ (O : OpenNormalSubgroup Q) (l : Q → Fin (S.r + 1) → Q → A) (D : _ → Set Q), (∀ v, D v = S.π v '' S.X.PointwiseFixingSubgroup (S.M v)) →
  (∀ f v, ContinuousOn (l f v) (D v ∩ O) ∧ ∀ u ∈ D v ∩ O, ‖l f v u‖ ≤ M ∧ (∀ w ∈ D v ∩ O, l f v (u * w) = l f v u + l f v w) ∧ ∀ o ∈ O, ∀ d ∈ D v, l (o * f * d) v u = l f v (d * u * d⁻¹)) →
  (∀ f i a, S.y (i, true) a ∈ O → l (f * S.τ i) (S.vx (i, false)) (S.y (i, false) a) + l f (S.vx (i, true)) (S.y (i, true) a) = 0) →
  ∃ m : Q → A, ContinuousOn m O ∧ (∀ u ∈ O, ‖m u‖ ≤ M ∧ ∀ w ∈ O, m (u * w) = m u + m w) ∧ ∀ f v, ∀ u ∈ D v ∩ O, m (f * u * f⁻¹) = l f v u
def DecompositionLocalConj : Prop := ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ V ∈ W.P, Z.Lo (W.De V) ∧ ∀ e, W.De (W.π e • V) = (W.De V).map (MulAut.conj e).toMonoidHom
def HomActionMatrixExists : Prop := ForAllUnramifiedBaseExtensions fun _ _ Y _ W => ∀ O h (x : Ix h → _), Y.IsSurfaceSystemOf O x → ∃ U T ρ, W.IsHomActionMatrix O x U T ρ
def SenOperatorWeightCriterion : Prop := ForAllUnramifiedBaseExtensions fun _ _ Y Z W => ∀ O h (x : Ix h → _) U T ρ, Y.IsSurfaceSystemOf O x → W.IsHomActionMatrix O x U T ρ → ∀ V ∈ W.P, (Z.HasWeightsZeroOneOn (W.De V) O ↔ ∃ w, (∀ i, w i = 0 ∨ w i = -1) ∧ W.X.IsHodgeTateAtValuation ρ V w) ∧
  (Z.HasWeightsZeroOneOn (W.De V) O → ∀ Θ, W.X.IsSenOperatorAt ρ V Θ → Θ * Θ = -Θ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (l ∈ Z.WeightHomSpan₂ (W.De V) O 0 ↔ Θ *ᵥ (l ∘ x ∘ finSumFinEquiv.symm) = 0))
def WeightsSpreadOverPlaces : Prop := ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ V ∈ W.P, ∀ V' ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) → Z.HasWeightsZeroOne₂ (W.De V')
def BaseCoordinateStatement : Prop := ForAllUnramifiedBaseExtensions fun p _ _ _ W => ∀ t ∈ adjoin (Qb p) W.S, Transcendental (Qb p) t → ∃ B : Set (Qb p), B.Finite ∧ ∀ V ∈ W.X.PP t Bᶜ, V ∈ W.P ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup (insert t W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup W.S
def SmoothFibreTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (S : NodalCurveWithGroup p Y.Q Y.g), S.k = 0 → S.r = 0 ∧ ∃ (T : BranchedGaloisCover (Qb p) Y.Q) (i : T.KK →ₐ[Qb p] S.X.Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (fx _ T.af ⊤).map i = S.M 0 ∧
  (∀ q, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = q) ∧ (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), ∀ z, i (T.af (S.π 0 s) z) = s (i z)) ∧ ∀ z, (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = 1 → s z = z) → z ∈ i.range
def FibreAtEachPlace : Prop := ForAllUnramifiedBaseExtensions fun p _ Y Z W => ∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) → Z.HoldsNearOne (W.De V) Z.H2 → ∀ X t, Transcendental (Qb p) t → (∃ S, Z.IsBoundedFibreOverLine (W.De V) X t S) ∧ ∀ S, Z.IsBoundedFibreOverLine (W.De V) X t S →
  ∀ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] O h (x : Ix h → _), Y.IsSurfaceSystemOf O x → (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan O x ζ = Z.W0 (W.De V) O x ζ) ∧ Dim p (S.CocycleValueSpan O x) ∧
    ∀ U T ρ Θ, W.IsHomActionMatrix O x U T ρ → W.X.IsSenOperatorAt ρ V Θ → Θ * Θ = -Θ ∧ ∀ α, α ∈ S.CocycleValueSpan O x 1 ↔ Θ *ᵥ (α ∘ finSumFinEquiv.symm) = 0
def CurveChangeOfConstants : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q k κ k' κ' : Type) [Group Q] [TopologicalSpace Q] [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field k'] [Field κ'] [Algebra k' κ']
  (f : k →+* k') (ι : κ ≃+* κ') (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (R' : (κ' ≃ₐ[k'] κ') → (Q → Q) → Prop), (∀ a, ι (algebraMap k κ a) = algebraMap k' κ' (f a)) →
  (∀ σ σ' c, (∀ y, ι (σ y) = σ' (ι y)) → R' σ' c → R σ c) → SurfaceActionLimitTower.IsCompleteCurveOuterAction p R → SurfaceActionLimitTower.IsCompleteCurveOuterAction p R'
def CurveFibreComparison : Prop := AA fun p _ _ Z A => ∀ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k → (SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e ∈ A, ⇑σ = Z.pr e ∧ c = Z.κ e) → Z.ExistsTowerActedOn A
def ForAllSurfaceGroupSettings (T : ∀ (_ _ : ℕ) (Q E : Type) [Group Q] [Group E], (Q →* E) → Subgroup E → (_ _ _ _ _ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    p ≠ 2 → Cv F D → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T p g Q E j ((ProPGrothendieck.Ge F).comap π) (SurfaceActionLimitTower.CurveFibrePointsDense p D j π) (∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ SurfaceActionLimitTower.FibreIsCompleteCurve p j π V) (∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ SurfaceActionLimitTower.IsHodgeTateWeightsZeroOne p j π V) (SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j) (SurfaceActionLimitTower.ActsOnSecondHomologyByCharacter p j π a b) (SurfaceActionLimitTower.HasOpenSymplecticImage p j π a b) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) (∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → SurfaceActionLimitTower.FibreIsCompleteCurve p j π V)
def N0 : Prop := ∀ T : ∀ (_ _ : ℕ) (Q E : Type) [Group Q] [Group E], (Q →* E) → Subgroup E → (_ _ _ _ _ _ _ _ : Prop) → Prop,
  (ForAllBaseExtensionNormalForms fun p _ Y Z W G o w d n h s c => T p Y.g Y.Q Z.E Z.j G d (∃ V ∈ W.P, o V) (∃ V ∈ W.P, w V) n h s c (∀ V ∈ W.P, o V)) → ForAllSurfaceGroupSettings T
def N1 : Prop := ForAllBaseExtensionNormalForms fun _ _ _ Z W _ o _ d n h _ _ => (∀ V ∈ W.P, o V → Z.ExistsTowerActedOn (W.De V)) ∧ (d → W.HasPlacesWithSmallValues o) ∧ (n ↔ Z.HasNoStableCyclicClass ⊤) ∧ (h ↔ ∀ e, Z.H2 e)
def N2 : Prop := ForAllBaseExtensionNormalForms fun _ _ _ Z W _ _ w _ _ _ _ _ => ∀ V, w V ↔ Z.HasWeightsZeroOne₂ (W.De V)
def SurfaceActionCore : Prop := ForAllBaseExtensionNormalForms fun _ _ _ Z W _ _ _ _ n _ _ c => (∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HoldsNearOne (W.De V) Z.H2) → n → c
def CyclotomicHomologyOfDense : Prop := ForAllUnramifiedBaseExtensions fun _ _ _ Z W => (W.HasPlacesWithSmallValues fun V => ∀ e ∈ W.De V, Z.H2 e) → ∀ V ∈ W.P, Z.HoldsNearOne (W.De V) Z.H2
def F1 : Prop := SurfaceActionLimitTower.ForAllSurfaceExtensionsOverCurve fun _ _ _ _ _ _ _ _ _ o w n _ _ _ => o → w ∧ n
def CurveWithInvolutionExists : Prop := ∀ (k : Type) [Field k] [CharZero k] (r : ℕ), ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M₀ M : IntermediateField k Ω), M₀ ≤ M ∧ relfinrank M₀ M = 2 ∧ Cv M₀ ∅ ∧ Cv M ∅ ∧
  ∀ [CharZero (algebraicClosure k Ω)] [IsAlgClosed (algebraicClosure k Ω)], IsFunctionFieldOfGenus (algebraicClosure k Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) r
def IsQuadraticTwist {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (ε : Z.E →* ℤˣ) : Prop := Continuous ε ∧ Function.Surjective (Z.pr.prod ε) ∧ (Z.pr.prod ε).ker = Z.j.range ∧
  (SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : padicAbsGaloisGroup p) c => ∃ e, ε e = 1 ∧ σ = Z.pr e ∧ c = Z.κ e) ∧ ∀ e q, Z.pr e = 1 → Z.κ e = MulAut.conj q → ε e = 1
def QuadraticTwistExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), p ≠ 2 → 2 ≤ r → ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (ε : _), Y.g = r ∧ IsQuadraticTwist Z ε
def TwistCyclotomicOnHomology : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) ε, IsQuadraticTwist Z ε → ∀ e, Z.H2 e
def LineWithDoubleCover : Prop := ForAllClosedCurveFields fun p _ X => ∀ u, Transcendental (Qb p) u → ∃ (D : Set (ValuationSubring ℚ_[p]⟮u ^ 2⟯)) (δ : (X.Ω ≃ₐ[ℚ_[p]⟮u ^ 2⟯] X.Ω) →* ℤˣ), Cv _ D ∧ Continuous δ ∧ (∃ s ∈ ProPGrothendieck.Ge _, δ s ≠ 1) ∧
  (∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → ∀ s, (∀ y, s y ∈ V ↔ y ∈ V) → s (X.c (X.ev V u)) = X.c (X.ev V u) → δ s = 1) ∧
  ∀ f ∈ ℚ_[p]⟮u ^ 2⟯, Transcendental ℚ_[p] f → ∀ ε > 0, ∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ ∃ c : algebraicClosure ℚ_[p] X.Ω, spectralNorm ℚ_[p] _ c < ε ∧ V.valuation (f - c) < 1
def SettingCounterexampleExists : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForAllSurfaceGroupSettings fun p g _ _ _ _ j G d o w n h _ _ a => p = q → g = r → d → o → w → n → h → a → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)
def SmoothNodalFibreExamples : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), p ≠ 2 → 2 ≤ r → (∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : UnramifiedBaseExtension Z), Y.g = r ∧ (∀ e, Z.H2 e) ∧ (W.HasPlacesWithSmallValues fun V => Z.ExistsTowerActedOn (W.De V)) ∧ Z.HasNoStableCyclicClass ⊤) ∧
  ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Y.g = r ∧ Z.IsExactOpenImage ∧ Z.HasWeightsZeroOne₂ ⊤ ∧ (∀ e, Z.H2 e) ∧ ¬ Z.HasNoStableCyclicClass ⊤
def OfB : Prop := (SystemsCocyclesSecondHomology → SystemActionOnSecondHomology) ∧ (ExtensionDictionary → NoStableClassDictionary ∧ TowerActionIsCurve) ∧ (SystemsCocyclesSecondHomology → SystemActionOnSecondHomology → ExactQuotientAction → ExtensionDictionary → NoStableClassDictionary → TowerActionIsCurve → CurveFibreWeights) ∧ (PlaceValuesAndConjugacy → CurveGroupComparison) ∧ (PlaceValuesAndConjugacy → SmallDegreeCoordinate → CurveGroupComparison → M1 → M2 → VertexCurveExists) ∧ (ExtensionDictionary → VertexCurveExists → SmoothFibreOfCurve) ∧ (ExtensionDictionary → NoStableClassDictionary → VertexCurveExists → SU → FibreOfStableClass) ∧ (SystemsCocyclesSecondHomology → SystemActionOnSecondHomology → ExactQuotientAction → ExtensionDictionary → NoStableClassDictionary → SmoothFibreOfCurve → FibreOfStableClass → FibreOfWeightsZeroOne) ∧ (SystemsCocyclesSecondHomology → SystemActionOnSecondHomology → WeightSpaceProperties → EigenspacesIsotropicComplement → WeightSpaceDimension) ∧
  (PlaceValuesAndConjugacy → CornerIsLinearForm → CocycleSpanRankAndBound → CornerGermSemilinear → SystemsCocyclesSecondHomology → WeightSpaceProperties → WeightSpaceDimension → CornerKernelWeightZero) ∧ (PlaceValuesAndConjugacy → CurveGroupComparison → CornerGermSemilinear → FibreTransport) ∧ (CurveGroupComparison → BoundedCochainGluing → LayerMayerVietoris) ∧ (PlaceValuesAndConjugacy → DecompositionLocalConj) ∧ (SystemsCocyclesSecondHomology → HomActionMatrixExists) ∧ (SenOperatorUnique → SystemsCocyclesSecondHomology → WeightSpaceProperties → DecompositionLocalConj → SenOperatorWeightCriterion) ∧ (PlaceValuesAndConjugacy → UnramifiedCoordinateExists → ShiftInvarianceOverLine → SystemsCocyclesSecondHomology → HomActionMatrixExists → SenOperatorWeightCriterion → WeightsSpreadOverPlaces) ∧ (PlaceValuesAndConjugacy → CurveGroupComparison → BaseCoordinateStatement ∧ SmoothFibreTower) ∧ (SystemsCocyclesSecondHomology → DecompositionLocalConj → FibreOfWeightsZeroOne → WeightSpaceDimension → CornerKernelWeightZero → SenOperatorWeightCriterion → FibreAtEachPlace) ∧
  (PlaceValuesAndConjugacy → N0) ∧ (PlaceValuesAndConjugacy → DecompositionLocalConj → CurveChangeOfConstants → CurveFibreComparison → N1) ∧ (N0 → N1 → N2 → DecompositionLocalConj → CurveFibreWeights → F1) ∧ (N0 → N1 → N2 → DecompositionLocalConj → CurveFibreWeights → WeightsSpreadOverPlaces → F1 → PlaceValuesAndConjugacy → BaseCoordinateStatement → SurfaceActionCore → SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion ∧ SurfaceActionLimitTower.OneFibreCriterion ∧ SurfaceActionLimitTower.AllFibresCurvesCriterion ∧ (CyclotomicHomologyOfDense → SurfaceActionLimitTower.DenseFibresCriterion)) ∧
  (CurveWithInvolutionExists → QuadraticTwistExists) ∧ (CurveChangeOfConstants → CurveFibreComparison → CurveFibreWeights → TwistCyclotomicOnHomology) ∧ (PlaceValuesAndConjugacy → LineWithDoubleCover) ∧ (PlaceValuesAndConjugacy → CurveChangeOfConstants → QuadraticTwistExists → TwistCyclotomicOnHomology → LineWithDoubleCover → F1 → SettingCounterexampleExists ∧ SurfaceActionLimitTower.NonInnerSurfaceExtensionExamples) ∧ (N0 → N1 → ExtensionDictionary → NoStableClassDictionary → SettingCounterexampleExists → SmoothNodalFibreExamples)
end ProPGrothendieck.SurfaceActionWeightCriterion
