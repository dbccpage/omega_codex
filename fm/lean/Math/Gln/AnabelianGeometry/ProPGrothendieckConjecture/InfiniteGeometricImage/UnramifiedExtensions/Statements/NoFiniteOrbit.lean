import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MarkedArithmeticStatement

namespace ProPGrothendieck.SO.W
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def HasNoFiniteProcyclicOrbit (p : ℕ) {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (j : Q →* E) (G : Subgroup E) : Prop := ∀ x ≠ (1 : Q), Filter.Tendsto (fun n : ℕ => x ^ p ^ n) .atTop (nhds 1) →
  ∀ U : OpenSubgroup E, ∃ e ∈ U, e ∈ G ∧ ∀ q, e * j x * e⁻¹ ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure.map j
def MovingCurveCriterion : Prop := M.ForallCharZeroBaseFields fun p _ K _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → ((SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P {{1}} j π ∧ ∃ l : ProPLevel p (⋃₀ {{1}}), IR.HasInfiniteOuterImageOnLevel j π l) ↔ HasNoFiniteProcyclicOrbit p j ((Ge F).comap π))
def MovingCurveCriterionComplexBase : Prop := M.ForallAlgClosedBases fun p _ k _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q _ _ _ _ _ _ _ _ _ _ j π => IR.IsHyperbolicCurveGroup (Q := Q) p P {{1}} → ((SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P {{1}} j π ∧ ∃ l : ProPLevel p (⋃₀ {{1}}), IR.HasInfiniteOuterImageOnLevel j π l) ↔ IR.SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π ∧ HasNoFiniteProcyclicOrbit p j ⊤)
end ProPGrothendieck.SO.W
