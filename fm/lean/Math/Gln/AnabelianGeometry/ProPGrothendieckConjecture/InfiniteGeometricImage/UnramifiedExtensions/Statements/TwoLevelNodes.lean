import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.NoFiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ArithmeticStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs

namespace ProPGrothendieck.SO.W
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open AbsoluteGrothendieck.ProcyclicUniformWeights (ConjCyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
abbrev UnmarkedLevel (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] := ProPLevel p (⋃₀ ({{1}} : Set (Set Q)))
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] (j : Q →* E)
def IsInfiniteOnLevel (G : Subgroup E) (l : UnmarkedLevel p Q) : Prop := IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∀ S : Finset (l.Y.Q → l.Y.Q), ∃ e ∈ G, ∀ c ∈ S, ∀ y, ¬ IR.InducesOnLevel j l e fun z => y * c z * y⁻¹
def HasStableGraphOnLevels (l₀ l : UnmarkedLevel p Q) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups l.Y.Q k 0), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) l.Y.g ∧ G.Rig ∧ (∀ e c, IR.InducesOnLevel j l e c → ∀ i, ∃ i', ConjCyc (G.c i') (c (G.c i))) ∧
  ∀ v, ¬ IsOpen (l₀.q '' {u | ∃ u' : l.O.toSubgroup, u'.1 = u.1 ∧ l.q u' ∈ G.D v})
end
def ForallExtensionsForPrimeSets (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (Q E : Type) [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q]
  [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (j : Q →* E), p ≠ 2 → p ∈ P → IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → Continuous j → Function.Injective j → j.range.Normal → T p Q E j
def LevelsCofinal₂ : Prop := ForallExtensionsForPrimeSets fun p _ Q _ _ _ _ _ _ _ => ∀ U : OpenSubgroup Q, (∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (q : U.toSubgroup →* Y.Q), Continuous q ∧ Function.Surjective q ∧ ∀ N : OpenNormalSubgroup U.toSubgroup, q.ker ≤ N ↔ ∃ n, N.toSubgroup.index = p ^ n) ∧
  ∃ l : UnmarkedLevel p Q, l.O.toOpenSubgroup ≤ U ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup
def InfiniteOnLevelDescends : Prop := ForallExtensionsForPrimeSets fun p _ Q E _ _ _ _ _ j => ∀ (G : Subgroup E) (l₀ l : UnmarkedLevel p Q), j.range ≤ G → IsInfiniteOnLevel j G l₀ → l.O ≤ l₀.O → IsOpenCharacteristicSubgroup l.O.toSubgroup → IsInfiniteOnLevel j G l
def InfiniteLevelOfNoFiniteOrbit : Prop := ForallExtensionsForPrimeSets fun p _ Q E _ _ _ _ _ j => ∀ G : Subgroup E, IsClosed (G : Set E) → j.range ≤ G → HasNoFiniteProcyclicOrbit p j G → ∃ l : UnmarkedLevel p Q, IsInfiniteOnLevel j G l
def DeepGraphsGiveFiniteOrbit : Prop := ForallExtensionsForPrimeSets fun p _ Q _ _ _ _ _ _ j => ∀ l₀ : UnmarkedLevel p Q, IsOpenCharacteristicSubgroup l₀.O.toSubgroup → (∀ U : OpenSubgroup Q, ∃ l : UnmarkedLevel p Q, l.O.toOpenSubgroup ≤ U ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ HasStableGraphOnLevels j l₀ l) → ¬ HasNoFiniteProcyclicOrbit p j ⊤
def FiniteOrbitOnDeepLevels : Prop := ForallExtensionsForPrimeSets fun p _ Q E _ _ _ _ _ j => ∀ G : Subgroup E, IsClosed (G : Set E) → j.range ≤ G → ¬ HasNoFiniteProcyclicOrbit p j G → ∃ N : OpenSubgroup Q, ∀ l : UnmarkedLevel p Q, l.O.toOpenSubgroup ≤ N → IsOpenCharacteristicSubgroup l.O.toSubgroup →
  ∃ x ≠ 1, ∃ V : OpenSubgroup E, ∀ e ∈ V, e ∈ G → ∀ c, IR.InducesOnLevel j l e c → ∃ q : l.Y.Q, c x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def NodesOnTwoLevels : Prop := M.ForallCharZeroBaseFields fun p _ K _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ _ j π => IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → ∀ l₀ l : UnmarkedLevel p Q, l.O ≤ l₀.O → IR.HasInfiniteOuterImageOnLevel j π l₀ → IR.HasInfiniteOuterImageOnLevel j π l → ¬ M.NoFiniteCyclicOrbitOnLevel j l₀ → ¬ M.NoFiniteCyclicOrbitOnLevel j l → HasStableGraphOnLevels j l₀ l
def NodesOnTwoLevelsComplexBase : Prop := M.ForallAlgClosedBases fun p _ k _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q _ _ _ _ _ _ _ _ _ _ j π => IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → IR.SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π → ∀ l₀ l : UnmarkedLevel p Q, l.O ≤ l₀.O → IR.HasInfiniteOuterImageOnLevel j π l₀ → IR.HasInfiniteOuterImageOnLevel j π l → ¬ M.NoFiniteCyclicOrbitOnLevel j l₀ → ¬ M.NoFiniteCyclicOrbitOnLevel j l → HasStableGraphOnLevels j l₀ l
def TwoLevelNodeImplications : Prop := (LevelsCofinal₂ → InfiniteLevelOfNoFiniteOrbit) ∧ (LevelsCofinal₂ → DeepGraphsGiveFiniteOrbit) ∧ (LevelsCofinal₂ → FiniteOrbitOnDeepLevels) ∧ (LevelsCofinal₂ → InfiniteOnLevelDescends → InfiniteLevelOfNoFiniteOrbit → DeepGraphsGiveFiniteOrbit → FiniteOrbitOnDeepLevels → (NodesOnTwoLevels → M.ArithmeticImageStatement → GeometricOrbitsForPrimeSet → SurfaceGraphMultiplier.FiniteOrbitFamilyNormalizer → MovingCurveCriterion) ∧ (NodesOnTwoLevelsComplexBase → M.P1 → MovingCurveCriterionComplexBase))
end ProPGrothendieck.SO.W
