import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame

def M1LimAt (n : ℕ) : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (π : E →* G) (π' : E' →* G),
    Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (U : Set G), Dense {h | ∃ g ∈ U, ∃ j : ℕ, 1 ≤ j ∧ h = g ^ j} →
  ∀ be : G → π.ker ≃ₜ* π'.ker,
    (∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e) ∧ PreservesCuspGroups π π' c c' (be g) ∧ MatchesOuterAction π π' (be g) g) →
  ∃ ga : π.ker ≃ₜ* π'.ker, PreservesCuspGroups π π' c c' ga ∧
    (∀ m, ∃ g ∈ U, ∀ x, (ga x)⁻¹ * be g x ∈ frattiniSeries₂ π'.ker l m) ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π' ga g) ∧
    ∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ Rig C lab) → MatchesOuterAction π π' ga g

def M1LimOf : Prop := TowerBasicProperties → WitnessBasicProperties → LimitOfMatches → DeepMatchedSubgroups → ∀ n, M1SepAt n → ConclusionAt₂ n → M1LimAt n

end G
end PadicSections
