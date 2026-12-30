import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

def PowersJointlyContinuous : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P],
  Continuous fun x : P × ProfiniteInt₃ => zp x.1 x.2

def CofinalInvariantSequence : Prop := ∀ (K : Type) [Group K], Group.FG K → ∃ Hn : ℕ → Subgroup K,
  (∀ n, (Hn n).FiniteIndex ∧ (Hn n).Normal) ∧ (∀ (φ : K →* K) n, (Hn n).map φ ≤ Hn n) ∧
  ∀ H : Subgroup K, H.FiniteIndex → ∃ n, Hn n ≤ H

def InducesProfiniteTopology (K G : Type) [Group K] [Group G] (f : K →* G) : Prop :=
  ∀ H : Subgroup K, H.Normal → H.FiniteIndex → ∃ M : Subgroup G, M.FiniteIndex ∧ M.comap f ≤ H

def LeftExactnessTest : Prop := ∀ (K G : Type) [Group K] [Group G] (f : K →* G), InducesProfiniteTopology K G f →
  Function.Injective (Hat.map f)

end P1
end PadicSections.GrothendieckTeichmullerTheory
