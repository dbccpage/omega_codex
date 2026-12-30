import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def surfaceGroupTorsionFree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ (x : F) (n : ℕ), 0 < n → x ^ n = 1 → x = 1

def commutingMemProcyclic : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ x y : F, x * y = y * x → ∃ c : F, x ∈ Cyc c ∧ y ∈ Cyc c

def existsMaximalProcyclic : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ c : F, c ≠ 1 → ∃ c' : F, c ∈ Cyc c' ∧ MaxCyc c'

def maximalProcyclicSelfNormalizing : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ c t : F, MaxCyc c → Cyc (t * c * t⁻¹) ≤ Cyc c → t ∈ Cyc c

def maximalProcyclicConjOfMeet : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ c c' t z : F, MaxCyc c → MaxCyc c' → z ≠ 1 →
      z ∈ Cyc c → z ∈ Cyc (t * c' * t⁻¹) → Cyc c = Cyc (t * c' * t⁻¹)

def maximalProcyclicMalnormal : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ c t : F, MaxCyc c → t ∉ Cyc c →
      Cyc c ⊓ Cyc (t * c * t⁻¹) = ⊥

def NonConjMaximalProcyclicMeetTrivial : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → ∀ c c' : F, MaxCyc c → MaxCyc c' → ¬ ConjCyc c c' →
      ∀ t : F, Cyc c ⊓ Cyc (t * c' * t⁻¹) = ⊥

def procyclicSubgroupProperties : Prop :=
  surfaceGroupTorsionFree p ∧ commutingMemProcyclic p ∧ existsMaximalProcyclic p ∧ maximalProcyclicSelfNormalizing p ∧
    maximalProcyclicConjOfMeet p ∧ maximalProcyclicMalnormal p ∧ NonConjMaximalProcyclicMeetTrivial p

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
