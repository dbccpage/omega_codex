import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.TowerLevels₃ (ProPLevel TowerHasGroupType PlaceStabilizers)
open ProPGrothendieck.OpenSubgroupCriterionThirdCase (Ba)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (c : MulAut Q)
def CommutesInOuterGroup₂ (A : Set E) : Prop := ∀ e ∈ A, ∃ q, c * κ e = κ e * c * MulAut.conj q
variable (p) in
def CommutesOnLevelHomology : Prop := ∀ O : OpenSubgroup Q, (∀ k : MulAut Q, Continuous k → ∀ u ∈ O, k u ∈ O) → ∀ᶠ e in 𝓝 (1 : E), ∀ F : Q → ℂ_[p], IsZeroExtendedHom O.toSubgroup F → ∀ y, F (κ e (c y)) = F (c (κ e y))
variable {J : Set Q} (l : ProPLevel p J) (j : Q →* E) (R : OpenSubgroup E) {E₁ : Type} [Group E₁] [TopologicalSpace E₁] (j₁ : l.Y.Q →* E₁) (κ₁ : E₁ →* MulAut l.Y.Q) (m₁ : R →* E₁)
def IsLevelExtensionGroup : Prop := Continuous j₁ ∧ Function.Injective j₁ ∧ (∀ e q, j₁ (κ₁ e q) = e * j₁ q * e⁻¹) ∧ Continuous m₁ ∧ Function.Surjective m₁ ∧ (∀ q, j q ∈ R ↔ q ∈ l.O) ∧
  (∃ N : OpenNormalSubgroup Q, (∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ l.O) ∧ N ≤ l.O ∧ (∀ k : MulAut Q, Continuous k → ∀ x ∈ N, k x ∈ N) ∧ ∀ e ∈ R, ∃ o ∈ l.O, ∀ x, o * x * o⁻¹ * (κ e x)⁻¹ ∈ N) ∧
  ∀ e : R, l.In (κ e) (κ₁ (m₁ e)) ∧ (∀ u : l.O.toSubgroup, e = j u → m₁ e = j₁ (l.q u)) ∧ (m₁ e = 1 → e.1 ∈ j.range) ∧ ∀ q, κ e = MulAut.conj q → q ∈ l.O
def IsCurveWithLiftedAction {Y : ClosedProPSurfaceGroup p} {I N Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (Φ : I → N → N) (k : I → MulAut Y.Q) (i : N → Ω) (P : RingAut Ω → Prop) : Prop := ∃ (T : BranchedGaloisCover Ω Y.Q) (B : Finset T.KK) (C : Finset Ω),
  T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin Ω B = fx Ω T.af ⊤ ∧ ∀ (s : RingAut Ω) e, P s → (∀ z ∈ C, s z = z) → (∀ z, s (i z) = i (Φ e z)) → ∃ τ, T.LiesOverWithActionFixing s τ (k e) B
def Kx {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Q) : Prop := ∀ (σ : k ≃+* k) (θ : RingAut (fx k T.af ⊤)), (∀ a, θ (algebraMap k _ a) = algebraMap k _ (σ a)) →
  (∀ (O : Place k T.KK) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∀ z, (θ z).1 ∈ O.1 ↔ z.1 ∈ O.1) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, τ z.1 = (θ z).1
end
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] (κ : E →* MulAut M.Q)
abbrev MarkedGroupWithDouble.L : Type 1 := ProPLevel p (⋃₀ In M.x)
variable {M}
def CentraliserInnerOnLevel (G : Set E) (l : M.L) : Prop := ∃ N : OpenSubgroup M.Q, ∀ (U : OpenSubgroup E) c v τ, M.RaisesMarksToPower c v τ → CommutesInOuterGroup₂ κ c (G ∩ U) → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ d, l.In c (MulAut.conj d)
variable {j' : M.Y.Q →* E'} {κ' : E' →* MulAut M.Y.Q} (W : Ba M.Y E' j' κ') (j : M.Q →* E) (m : E →* E')
def OuterCentraliserHypotheses : Prop := IsAlgClosed W.N ∧ M.IsDoubleOfExtension j κ (fun e => cyclotomicCharacter W.N p (W.Φ (m e)).toRingEquiv) j' κ' m ∧ MovesEnough p M.a M.b M.x ((κ ·) '' {e | ∀ z, IsAlgebraic W.K z → W.Φ (m e) z = z})
end
def ForallMarkedExtensionPair (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E E' : Type) [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] (j' : M.Y.Q →* E') (κ' : E' →* MulAut M.Y.Q),
    Ba M.Y E' j' κ' → (M.Q →* E) → (E →* MulAut M.Q) → (E →* E') → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E E' : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (j' : M.Y.Q →* E') κ' W j κ m,
    Continuous j' → Function.Injective j' → (∀ e q, j' (κ' e q) = e * j' q * e⁻¹) → OuterCentraliserHypotheses κ W j m → T p M E E' j' κ' W j κ m
def ForallStableLevelsWithGroups {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {J : Set Q} (j : Q →* E) (κ : E →* MulAut Q)
    (T : ∀ (l : ProPLevel p J) (R : OpenSubgroup E), (R → MulAut l.Y.Q) → Prop) : Prop := ∀ (l : ProPLevel p J) R (E₁ : Type) [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁] [CompactSpace E₁] [T2Space E₁]
  [TotallyDisconnectedSpace E₁] (j₁ : l.Y.Q →* E₁) κ₁ m₁, TowerLevels₃.IsStableUnderAction κ l.O → IsLevelExtensionGroup κ l j R j₁ κ₁ m₁ → T l R fun e => κ₁ (m₁ e)
def LevelGroupExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : M.Q →* E) κ (l : M.L),
  Continuous j → Function.Injective j → (∀ e q, j (κ e q) = e * j q * e⁻¹) → TowerLevels₃.IsStableUnderAction κ (⋃₀ In M.x) → TowerLevels₃.IsStableUnderAction κ l.O → ¬ ForallStableLevelsWithGroups j κ fun l' _ _ => l' ≠ l
def FrameLogarithm : Prop := SurfaceGroupOuterActions.K.ForAllFreeProPFrames fun p _ X => ∀ d : X.E, X.χ d = 1 → Tendsto (fun k : ℕ => d ^ p ^ k) atTop (𝓝 1) → (∀ e ∈ X.G, e * d * e⁻¹ * d⁻¹ ∈ X.j.range) →
  ∃ ν : SurfaceGroupOuterActions.Fam p X.E, SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ 0 ν ∧ SurfaceGroupOuterActions.K.CommutesWithGeometric ν ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → ν ι ρ = 0 → ∀ᶠ k in atTop, ρ (d ^ p ^ k) = 1
def FrameCentraliserNearOne : Prop := SurfaceGroupOuterActions.K.Y.ForallFramesWithMarks fun _ _ X _ => Function.Injective X.κ → ∀ O, SurfaceGroupOuterActions.K.IsOpenStableSubgroup₂ O → ∀ᶠ d in 𝓝 (1 : X.E), X.χ d = 1 → (∀ e ∈ X.G, e * d * e⁻¹ * d⁻¹ ∈ X.j.range) → ∀ F : X.F, IsZeroExtendedHom O F → ∀ y, F (X.κ d y) = F y
def CentraliserOfOpenImageMotion : Prop := ForallActionWithDouble fun p _ M Z E _ _ _ κ m => IsOpen (Z.pr.range : Set (padicAbsGaloisGroup p)) → MovesEnough p M.a M.b M.x ((κ ·) '' {e | Z.pr (m e) = 1}) → ∀ (U : OpenSubgroup E) c v τ, M.RaisesMarksToPower c v τ →
  CommutesInOuterGroup₂ κ c ({e | Z.pr (m e) = 1} ∩ U) → CommutesOnLevelHomology p κ c
def SmoothFibreLevelRigidity : Prop := ForallActionWithDouble fun p _ M Z _ _ _ _ κ m => ∀ A (l : M.L), Z.Lo A → FibreIsMarkedCurve κ m A → TowerLevels₃.IsStableUnderAction κ l.O → ∃ N : OpenSubgroup M.Q, ∀ c v τ, M.RaisesMarksToPower c v τ → CommutesOnLevelHomology p κ c → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ d, l.In c (MulAut.conj d)
def TowerOfFamily : Prop := TowerLevels₃.ForAllLevelExtensions fun p _ k Q _ E _ _ _ _ _ _ _ _ _ j π _ => ∀ 𝓘, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π → ∃ (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), TowerHasGroupType p {p} T ∧ PlaceStabilizers k T.af = 𝓘 ∧ Kx T ∧ TowerLevels₃.IsSmoothSemilinearAction₂ π Φ ∧ Φ.comp j = T.af
def ModelWithMarks : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k M.Q) (B : Finset T.KK), PlaceStabilizers k T.af = In M.x → Kx T →
  ∃ C : Finset k, ∀ s : k ≃+* k, (∀ a ∈ C, s a = a) → ∃ τ μ v t, T.LiesOverWithActionFixing s τ μ B ∧ M.RaisesMarksToPower μ v t
def X4 : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y E _ _ j κ W => IsSubPadic p W.K → IsAlgClosed W.N → ∃ (W₀ : Ba Y E j κ) (f : W₀.N →+* W.N), Countable W₀.K ∧ IsSubPadic p W₀.K ∧ IsAlgClosed W₀.N ∧
  ∀ z, (IsAlgebraic W₀.K z → IsAlgebraic W.K (f z)) ∧ ∀ e, f (W₀.Φ e z) = W.Φ e (f z)
def MarkedGroupOverPadics : Prop := ForallMarkedExtensionPair fun p _ M _ _ _ _ _ _ _ _ W _ κ _ => ∀ ι (Z : Ac M.Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → ∃ (E₂ : Type) (_ : Group E₂) (_ : TopologicalSpace E₂) (_ : IsTopologicalGroup E₂) (_ : CompactSpace E₂) (_ : T2Space E₂)
  (j₂ : _) (κ₂ : _) (m₂ : E₂ →* Z.E), M.IsDoubleOfExtension j₂ κ₂ (fun e => padicCyclotomicChar (Z.pr (m₂ e))) Z.j Z.κ m₂ ∧ κ₂.range ≤ κ.range ∧ MovesEnough p M.a M.b M.x ((κ₂ ·) '' {e | Z.pr (m₂ e) = 1})
def SmallConstantMapsActOnLevels : Prop := ForallMarkedExtensionPair fun p _ M _ _ _ _ _ _ _ _ W j κ m => ∀ ι (Z : Ac M.Y) (V : HigherBaseExtension Z) [CharZero V.Ω] i y (E₂ : Type) [Group E₂] [TopologicalSpace E₂] [IsTopologicalGroup E₂] [CompactSpace E₂] [T2Space E₂] j₂ κ₂ (m₂ : E₂ →* Z.E)
  (T : BranchedGaloisCover V.Ω M.Q) (Φ : E₂ →* RingAut T.KK), W.IsPadicBaseChange ι V i y → M.IsDoubleOfExtension j₂ κ₂ (fun e => padicCyclotomicChar (Z.pr (m₂ e))) Z.j Z.κ m₂ → TowerHasGroupType p {p} T → PlaceStabilizers V.Ω T.af = In M.x → Kx T → TowerLevels₃.IsSmoothSemilinearAction₂ (V.π.comp m₂) Φ → Φ.comp j₂ = T.af →
  ForallStableLevelsWithGroups j κ fun l _ k => CentraliserInnerOnLevel κ₂ {e | Z.pr (m₂ e) = 1} l → IsCurveWithLiftedAction (fun e => W.Φ (m e.1)) k i fun s => ∃ σ : Qb p ≃+* Qb p, ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)
def DL : Prop := ForallMarkedExtensionPair fun p _ M _ _ _ _ _ _ _ _ W j κ m => ∀ ι (Z : Ac M.Y) (V : HigherBaseExtension Z) [CharZero V.Ω] i y, W.IsPadicBaseChange ι V i y → ForallStableLevelsWithGroups j κ fun (_ : M.L) _ k =>
  (IsCurveWithLiftedAction (fun e => W.Φ (m e.1)) k i fun s => ∃ σ : Qb p ≃+* Qb p, ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)) →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i' : W.N →+* Ω), IsCurveWithLiftedAction (fun e => W.Φ (m e.1)) k i' fun _ => True
def OuterCentraliserCriterion : Prop := ForallMarkedExtensionPair fun p _ M _ _ _ _ _ _ _ _ W j κ m => IsSubPadic p W.K → (∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (T : BranchedGaloisCover k M.Q), Nonempty (k →+* Qb p) ∧ TowerHasGroupType p {p} T ∧ PlaceStabilizers k T.af = In M.x) ∧
  ForallStableLevelsWithGroups j κ fun (_ : M.L) _ k => ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i' : W.N →+* Ω), IsCurveWithLiftedAction (fun e => W.Φ (m e.1)) k i' fun _ => True
def LevelActionContinuous : Prop := TowerLevels₃.ForAllLevelExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π κ => ∀ J, ForallStableLevelsWithGroups j κ fun (l : ProPLevel p J) _ k => (IsCurveWithLiftedAction (fun e => π e.1) k id fun _ => True) → ∃ T, l.ActsOnLevelTowerNearOne π κ T
def OfX : Prop := (FrameLogarithm → SurfaceGroupOuterActions.K.Y.FramedMarkedGroupExists → SurfaceGroupOuterActions.K.Y.CommutingOperatorKillsHomology₂ → FrameCentraliserNearOne) ∧ (SurfaceGroupOuterActions.K.Y.MotionFiniteIndexNotInner → FrameCentraliserNearOne → CentraliserOfOpenImageMotion) ∧ (DoubleOfMapProperties → LevelGroupExists → SmoothFibreLevelRigidity) ∧ (DoubleOfMapProperties → SurfaceGroupOuterActions.K.Y.MotionFiniteIndexNotInner → MarkedGroupOverPadics) ∧ (DoubleOfMapProperties → ModelWithMarks → SmallConstantMapsActOnLevels) ∧ (DoubleOfMapProperties → DL) ∧
  (SurfaceGroupOuterActions.K.Y.MotionAndWeightsConsequence → ExistsCurveFibreOfWeights → ClosedGroupLawOverCoverings → GeometricOfCurveFibre → CentraliserOfOpenImageMotion → SmoothFibreLevelRigidity → TowerOfFamily → X4 → MarkedGroupOverPadics → SmallConstantMapsActOnLevels → DL → OuterCentraliserCriterion) ∧ (DoubleExists → DoubleOfMapProperties → DoubleOfExtension → LevelGroupExists → OuterCentraliserCriterion → LevelActionContinuous → AllTypesOverSubPadicField)
end ProPGrothendieck.MarkedSurfaceGroups
