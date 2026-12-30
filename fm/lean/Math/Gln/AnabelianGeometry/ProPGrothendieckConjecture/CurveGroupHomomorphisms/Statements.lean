import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KernelSteps

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
structure InF : Prop where
  gn : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], GenusBasicProperties k
  ga : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], TowerGaloisCorrespondence k Q
  auxiliaryFullCondition : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], FullTowerSolutionEqTop k Q
  twistAux₂ : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], SolutionsMoveAlongTwist k Q
  bcx : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], TowerConstantExtensionExists k k' Q
  gluing₂ : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], LinearDisjointnessGluing k k' Q
  up : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], SolutionAscendsConstantExtension k k' Q
  dn : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k']
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], SolutionDescendsConstantExtension k k' Q
  tf : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), SurfaceGroupTorsionFree₂ p Q a b
structure PadicConstantsStatements : Prop where
  ine : ∀ (p : ℕ) [Fact p.Prime], PadicInertiaDescription p
  auxiliary_statement_holds₄ : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), SurfaceTowerSolutionStable p Q a b
  loc : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), PadicSurfaceTowerHasSolution p Q a b
  iso : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), SurfaceTowerUniqueMorphism p Q a b
  unq : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), SurfaceTowerSolutionUnique p k Q a b
structure ConstantDescentStatements : Prop where
  bst : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], StabilityUnderConstantExtension p k Q a b K
  descent_to_countable_constants : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], DescentToCountableConstants p k Q a b K
  emb : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], ConstantsEmbedInPadicClosure p k K
def allMaximalProPQuotientType : Prop := ∀ (p : ℕ) [Fact p.Prime], ProPKernelProperty p
def allQuotientTowerExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], QuotientTowerExists k Q G
def allOpenSubgroupTowerLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], OpenSubgroupTowerLevels p k Q G
def allEquivariantEmbeddingUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], UniqueTowerMorphism₂ p k Q a b G
def allUniqueTowerMorphism : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], UniqueTowerMorphism p k G K
def allCurveTowerCofinalLevels : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G], CurveTowerLevels p G
def aTS : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], SubPadicSurfaceTowerHasSolution p k Q a b K
def allCurveGroupTowerProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k], SurfaceTowerTheorem p k Q a b K
end ProPGrothendieck
