import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CyclotomicSecondHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
def Og {E : Type} (κ : E → MulAut Y.Q) (G : Set E) : Prop := ∃ N : ℕ, ∀ u v : Fin Y.g → Y.Q, (∀ l m : Y.ContinuousPadicHom, om p u v l.1 m.1 = om p Y.a Y.b l.1 m.1) →
  (∀ (l : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ N ∣ (l.1 (u i / Y.a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l.1 (v i / Y.b i)).toAdd) → ∃ e ∈ G, ∀ (l : Y.ContinuousPadicHom) i, l.1 (κ e (Y.a i)) = l.1 (u i) ∧ l.1 (κ e (Y.b i)) = l.1 (v i)
variable {Y} (Z : Ac Y) (A : Subgroup Z.E) (c : MulAut Y.Q)
def CommutesInOuterGroup : Prop := ∀ e ∈ A, ∃ q, c * Z.κ e = Z.κ e * c * MulAut.conj q
def CommutesOnHomology : Prop := ∀ O : OpenSubgroup Y.Q, (∀ κ : MulAut Y.Q, Continuous κ → ∀ u ∈ O, κ u ∈ O) → Z.HoldsNearOne A fun e => ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → ∀ u ∈ O, l (Z.κ e (c u)) = l (c (Z.κ e u))
def GeometricCentraliserDiscrete : Prop := ∃ N : OpenSubgroup Y.Q, ∀ (U : OpenNormalSubgroup Z.E) (c : MulAut Y.Q), Continuous c → CommutesInOuterGroup Z (Z.pr.ker ⊓ U) c → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ q, c = MulAut.conj q
variable {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (W : Ba Y E j κ)
def HasCyclotomicSecondHomology : Prop := IsAlgClosed W.N ∧ (∀ e, AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (cyclotomicCharacter W.N p (W.Φ e).toRingEquiv : ℤ_[p]ˣ)) ∧ Og Y κ {e | ∀ z, IsAlgebraic W.K z → W.Φ e z = z}
def IsAsymptoticallyCentral {X : SurfaceGroupOuterActions.Fr p} (d : X.E) : Prop := X.χ d = 1 ∧ Tendsto (fun k : ℕ => d ^ p ^ k) atTop (𝓝 1) ∧ ∀ e ∈ X.G, ∃ q : ℕ → X.Q, Tendsto q atTop (𝓝 1) ∧ ∀ k, e * d ^ p ^ k = X.j (q k) * d ^ p ^ k * e
end
def OpenQuotientStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q) (G H : Subgroup E),
  (Continuous fun x : E × Y.Q => κ x.1 x.2) → IsClosed (G : Set E) → IsClosed (H : Set E) → H ≤ G → H.relIndex G ≠ 0 → Og Y κ G → Og Y κ H
def UniversalActionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), ∃ Z' : Ac Y, (∀ (c : MulAut Y.Q) σ, Continuous c → ∃! e, Z'.κ e = c ∧ Z'.pr e = σ) ∧
  ∀ Z : Ac Y, ∃ φ : Z.E →* Z'.E, Continuous φ ∧ ∀ e, Z'.κ (φ e) = Z.κ e ∧ Z'.pr (φ e) = Z.pr e
def LogarithmFamilyExists : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ d : X.E, IsAsymptoticallyCentral d → ∃ ν : SurfaceGroupOuterActions.Fam p X.E, SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ 0 ν ∧ SurfaceGroupOuterActions.CommutesWithGeometricPart ν ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → ν ι ρ = 0 →
  ∀ᶠ k in atTop, ρ (d ^ p ^ k) = 1
def T0 : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ d : X.E, IsAsymptoticallyCentral d → ∀ O, SurfaceGroupOuterActions.C.IsOpenActionStableSubgroup O → ∃ k, ∀ f : X.F, SurfaceGroupOuterActions.C.IsZeroExtendedHom O f → ∀ q, f (X.κ (d ^ p ^ k) q) = f q
def CentraliserAuxiliaryStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (U : OpenNormalSubgroup Z.E) (c : MulAut Y.Q), (∀ e, Z.H2 e) → IsOpen (Z.pr.range : Set (padicAbsGaloisGroup p)) → Z.HasOpenImage₂ → Continuous c →
  CommutesInOuterGroup Z (Z.pr.ker ⊓ U) c → CommutesOnHomology Z ⊤ c
def SmoothFibreRigidity : Prop := SurfaceActionWeightCriterion.AA fun _ _ Y Z A => ∀ X t S, Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → Z.IsBoundedFibreOverLine A X t S → S.k = 0 → ∃ N : OpenSubgroup Y.Q, ∀ c : MulAut Y.Q, Continuous c → CommutesOnHomology Z A c → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ q, c = MulAut.conj q
def SmoothFibreExists : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun _ _ _ Z W => (∀ x, Z.HasWeightsZeroOne₂ (W.De x) ∧ Z.HoldsNearOne (W.De x) Z.H2) → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit Z.j → ∃ x X t S, Z.IsBoundedFibreOverLine (W.De x) X t S ∧ S.k = 0
def DiscreteCentraliserOfOpenImage : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z W => (∀ e, Z.H2 e) → Z.HasOpenImage₂ → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p W.π ∧ GeometricCentraliserDiscrete Z
def M2 : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ _ k _ _ _ T => Nonempty (k →+* Qb p) → ∀ B : Finset T.KK, ∃ C : Finset k, ∀ s : k ≃+* k, (∀ a ∈ C, s a = a) → ∃ τ κ, T.LiesOverWithActionFixing s τ κ B
def DiscreteCentraliserCurveProperty : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) [CharZero V.Ω] i y, W.IsPadicBaseChange ι V i y → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p V.π → GeometricCentraliserDiscrete Z →
  W.CurveActionAgreesNearIdentity i fun s => ∃ σ : Qb p ≃+* Qb p, ∀ a, s (algebraMap _ _ a) = algebraMap _ _ (σ a)
def GeometricElementsLift : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → IsAlgClosed W.N → ∀ e, (∀ z, IsAlgebraic W.K z → W.Φ e z = z) → ∃ s : V.Ω ≃ₐ[Qb p] V.Ω, ∀ z, s (i z) = i (W.Φ e z)
def BaseChangeOpenImage : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun _ _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → HasCyclotomicSecondHomology W → (∀ e, Z.H2 e) ∧ Z.HasOpenImage₂
def X3 : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y E _ _ j κ W => IsSubPadic p W.K → HasCyclotomicSecondHomology W → ∃ (W₀ : Ba Y E j κ) (f : W₀.N →+* W.N), Countable W₀.K ∧ IsSubPadic p W₀.K ∧ HasCyclotomicSecondHomology W₀ ∧ ∀ e z, f (W₀.Φ e z) = W.Φ e (f z)
def OpenImageMainStatement : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ _ _ _ _ _ _ W => IsSubPadic p W.K → HasCyclotomicSecondHomology W → W.HoldsForAllEmbeddings
def OfL : Prop := (LogarithmFamilyExists → T0) ∧ (OpenQuotientStatement → T0 → CentraliserAuxiliaryStatement) ∧ (UniversalActionExists → SmoothFibreRigidity) ∧ (RestrictionToLine₂ → SmoothFibreExists) ∧ (WeightsSpreadOverPoints → SurfaceActionLimitTower.M.HigherBaseCore → SurfaceActionLimitTower.M.OpenImageGivesWeights → CentraliserAuxiliaryStatement → SmoothFibreRigidity → SmoothFibreExists → DiscreteCentraliserOfOpenImage) ∧ (CurveModelExists → M2) ∧ (OpenSubgroupCriterionThirdCase.G2 → M2 → DiscreteCentraliserCurveProperty) ∧ (OpenQuotientStatement → OpenSubgroupCriterionFirstCase.GeometricElementsLift → BaseChangeOpenImage) ∧ (OpenSubgroupCriterionThirdCase.CountableDetectingSet → OpenSubgroupCriterionThirdCase.SubfieldOverSmallConstants → X3) ∧
  (X3 → OpenSubgroupCriterionThirdCase.BaseChangeOfConstants → BaseChangeOpenImage → DiscreteCentraliserOfOpenImage → DiscreteCentraliserCurveProperty → OpenSubgroupCriterionThirdCase.ConstantEmbeddingProperty → OpenImageMainStatement) ∧ (OpenSubgroupCriterionThirdCase.SubPadicFinitelyGenerated → OpenSubgroupCriterionThirdCase.CoordinatesAndPoints → OpenSubgroupCriterionThirdCase.OpenSubgroupExtension → OpenImageMainStatement → SurfaceActionLimitTower.OneFibreCriterionSubPadic → SurfaceActionLimitTower.OneFibreOrOpenImageCriterion) ∧ (SurfaceActionLimitTower.HypothesesJointlySatisfiable → SurfaceActionLimitTower.CyclotomicSecondHomologyMembers)
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
