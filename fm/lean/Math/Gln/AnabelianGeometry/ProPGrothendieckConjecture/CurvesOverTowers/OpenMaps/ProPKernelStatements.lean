import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.CuspPoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.InertiaImageStatements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (R : Subgroup (X.Au × X'.Au)) (D : CurveWithCusps X)
def ProPQuotientKernel₂ : Subgroup X.Au := sInf {H | A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ ∃ e, H.relIndex A.J = p ^ e}
def IsGraphOntoGeometricGroup : Prop := A'.IsHyperbolic₂ ∧ (∀ g ∈ R, g.1 ∈ A.J → g.2 ∈ A'.J) ∧ (∀ s ∈ A.J, ∃ s', (s, s') ∈ R) ∧ (∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R) ∧ ∀ A₁', A'.IsCoveringWithSameCusps A₁' → ∃ A₁, IsPulledBackLevel A A' R A₁ A₁'
def LiesBelowProPOnto : Prop := D.IsHyperbolic₂ ∧ A.J ≤ D.J ∧ D.J ≤ A.J ⊔ ProPQuotientKernel₂ D
def MatchesProPKernels : Prop := LiesBelowProPOnto A D ∧ ∀ g ∈ R, g.1 ∈ A.J → (g.1 ∈ ProPQuotientKernel₂ D ↔ g.2 ∈ ProPQuotientKernel₂ A')
def nH : ℕ := {l : X.Au → ZMod (p ^ 1) | A.IsHomExtendedByZero (pure 0) l}.ncard
variable {Q : Type} [Group Q] [TopologicalSpace Q] (a : HyperbolicCurves.Cu X Q)
def IsProPQuotientMap : Prop := a.J = A.J ∧ (∀ g ∈ R, g.1 ∈ A.J → (a.π g.1 = 1 ↔ g.2 ∈ ProPQuotientKernel₂ A')) ∧ ∀ H', A'.IsCoveringGroup H' → ProPQuotientKernel₂ A' ≤ H' → ∃ O : OpenSubgroup Q, ∀ g ∈ R, g.1 ∈ A.J → (a.π g.1 ∈ O ↔ g.2 ∈ H')
end
def ForallCurvePairsWithOpenGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (X X' : ClosedCurveField p), CurveWithCusps X → CurveWithCusps X' → Subgroup (X.Au × X'.Au) → Prop) : Prop := ForallCurvesWithCusps fun p _ X A => ∀ X' A' R, IsGraphOntoGeometricGroup A A' R → T p X X' A A' R
def ProPQuotientMapExists : Prop := ∀ T, SurfaceGroupCocycleLayers.ForallPlaceDataOntoGroup T → ForallCurvePairsWithOpenGraphs fun p _ X _ A A' R => ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (a : HyperbolicCurves.Cu X Q), (∀ q, ∃ s ∈ a.J, a.π s = q) ∧ IsProPQuotientMap A A' R a ∧ T p X Q a
def ClassWithFormOnQuotient : Prop := SurfaceGroupCocycleLayers.ForallPlaceDataOntoGroup fun p _ _ _ _ _ a => ∀ A X' (A' : CurveWithCusps X') R A₀ e e', IsProPQuotientMap A A' R a → IsGraphOntoGeometricGroup A A' R → CurveWithCusps.IsCoveringWithSameCusps A₀ A → A₀.IsPadicClass p e → ¬ IsClassWithoutForm A₀ e → A'.IsPadicClass p e' → MatchAlongGraph A R e e' → SurfaceGroupCocycleLayers.HasClassWithNonzeroForm a
def SubnormalQuotientTheorem : Prop := SurfaceGroupCocycleLayers.ForallPlaceDataOntoGroup fun _ _ X _ _ _ a => ∀ n B, Birational₂.IsSubnormalUpToFiniteIndex n B → SurfaceGroupCocycleLayers.HasClassWithNonzeroForm a → (HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ B → ∀ g ∈ a.J, a.π g = 1 → a.π (s * g * s⁻¹) = 1) →
  (¬ HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ B → ∃ q, ∀ g ∈ a.J, a.π (s * g * s⁻¹) = q * a.π g * q⁻¹) → ∃ a', SurfaceGroupCocycleLayers.IsExtensionOfAction a a' ∧ a'.IsProPGroupOfCurve₂
def ProPKernelCurveExists : Prop := SurfaceGroupCocycleLayers.ForallTopologicalGroupsOfType fun p _ Q _ _ => ∀ (X : ClosedCurveField p) (a : HyperbolicCurves.Cu X Q), a.IsProPGroupOfCurve₂ → ∃ D : CurveWithCusps X, D.J = a.J ∧ D.IsHyperbolic₂ ∧ ∀ s ∈ D.J, a.π s = 1 ↔ s ∈ ProPQuotientKernel₂ D
def NotInnerNearOne : Prop := AHj fun _ _ X X' A A' _ R => HasInfiniteImageOnAllLevels (R.map (X'.res.comp (MonoidHom.snd _ _))) A' → ∀ A₁', A'.IsCoveringWithSameCusps A₁' → ¬ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → ∃ d ∈ A₁'.J, ∀ u ∈ A₁'.J, d * s' * u * (d * s')⁻¹ * u⁻¹ ∈ ProPQuotientKernel₂ A₁'
def CurvesOnDeepLevels : Prop := AHj fun _ _ _ _ A A' _ R => ∃ A₀', A'.IsCoveringWithSameCusps A₀' ∧ ∀ A₁ A₁', IsPulledBackLevel A A' R A₁ A₁' → A₁'.J ≤ A₀'.J → ∃ D, MatchesProPKernels A₁ A₁' R D
def InertiaNontrivialAtCusp : Prop := ForallCurvesWithCusps fun _ _ X A => ∀ D : CurveWithCusps X, D.IsHyperbolic₂ → A.J ≤ D.J → ∀ V ∈ D.C, ∃ s ∈ A.J, s • V = V ∧ s ∉ ProPQuotientKernel₂ D
def CurveBelowUnique : Prop := ForallCurvesWithCusps fun _ _ _ A => ∀ D D', LiesBelowProPOnto A D → LiesBelowProPOnto A D' → A.J ⊓ ProPQuotientKernel₂ D = A.J ⊓ ProPQuotientKernel₂ D' → D.J = D'.J
def CurveBelowNormalized : Prop := ForallCurvePairsWithOpenGraphs fun _ _ _ _ A A' R => ∀ D, MatchesProPKernels A A' R D → ∀ g ∈ R, A.NormalisesGroupAndCusps g.1 → A'.NormalisesGroupAndCusps g.2 → D.NormalisesGroupAndCusps g.1
def CurveBelowInvariantsAgree : Prop := ForallCurvePairsWithOpenGraphs fun _ _ _ _ A A' R => ∀ D r c, MatchesProPKernels A A' R D → A'.RankCuspCondition r c → D.RankCuspCondition r c
def PrimeToPQuotient : Prop := ForallCurvePairsWithOpenGraphs fun p _ X _ A A' R => ∀ A₁ A₁' D, IsPulledBackLevel A A' R A₁ A₁' → MatchesProPKernels A₁ A₁' R D → (∀ s ∈ A'.J, A₁'.NormalisesGroupAndCusps s) → (∀ s ∈ A.J, D.NormalisesGroupAndCusps s) → ¬ p ∣ A₁'.J.relIndex A'.J → ∃ E : CurveWithCusps X, E.J = A.J ⊔ D.J ∧ E.C = D.C ∧ nH E = nH A'
def HurwitzFormulaPrimeIndex : Prop := ForallCurvesWithCusps fun p _ X E => ∀ (D : CurveWithCusps X) m c, D.IsHyperbolic₂ → D.J ≤ E.J → D.C = E.C → (∀ s ∈ E.J, D.NormalisesGroupAndCusps s) → (D.J.relIndex E.J).Prime → D.RankCuspCondition (m * D.J.relIndex E.J) c → nH E = p ^ (m + c) → E.IsCoveringGroup D.J
def LevelActionNoFixedPoint : Prop := ForallCurvePairsWithOpenGraphs fun p _ _ _ A A' R => ∀ A₁ A₁' D, IsPulledBackLevel A A' R A₁ A₁' → MatchesProPKernels A₁ A₁' R D → (∀ s ∈ A'.J, A₁'.NormalisesGroupAndCusps s) → (A₁'.J.relIndex A'.J).Prime → A₁'.J.relIndex A'.J ≠ p → ∀ s ∈ A.J, ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → s • V = V → s ∈ A₁.J ∨ V ∈ D.C
def OpenMapGraphConjugate : Prop := AHj fun p _ X X' _ _ _ R => ∃ τ : padicAbsGaloisGroup p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' = τ * X.res s * τ⁻¹
def OpenMapImplications : Prop := (ProPQuotientMapExists → ClassWithFormOnQuotient → SubnormalQuotientTheorem → ProPKernelCurveExists → NotInnerNearOne → SHj → NZj → InfiniteImageCovering → CurvesOnDeepLevels) ∧ (InertiaNontrivialAtCusp → CurveBelowUnique → CurveBelowNormalized) ∧ (CurveBelowNormalized → CurveBelowInvariantsAgree → PrimeToPQuotient → HurwitzFormulaPrimeIndex → LevelActionNoFixedPoint) ∧ (CurvesOnDeepLevels → InertiaNontrivialAtCusp → LevelActionNoFixedPoint → SHj → TUj → OpenMapGraphConjugate) ∧ (OpenMapGraphConjugate → HyperbolicCurveHomTheorem)
end ProPGrothendieck.CurvesOverTowers.K
