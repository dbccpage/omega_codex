import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.FillingQuotients
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ConjugatePlaceStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace CuspGeneratorNontrivial
open B HR MultiplicityOne₂ Fin1

variable {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem towHyp (C : Cv l) (hl : l.Prime) (S : Set (HPlace C.k C.L)) (hS : twHypS S) :
    twTowHyp C.k C.L C.A l S :=
  ⟨C.hyp.1, C.hyp.2.2.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl, C.hyp.2.2.2.1, hS⟩

theorem cuspSubgroup_eq_bot_of_eq_one [T2Space E] (π : E →* G) (c : Fin n → π.ker) (i : Fin n) (h : c i = 1) :
    GenusZeroNumberField.KernelMarkedClosure π.ker c i = ⊥ := by
  unfold GenusZeroNumberField.KernelMarkedClosure
  rw [h, Subgroup.zpowers_one_eq_bot]
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl ?_) bot_le
  show IsClosed ({1} : Set π.ker)
  exact isClosed_singleton

theorem c_ne_one [T2Space E] (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker) (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab))
    (e : E) (hl : l.Prime) (hW : FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e) (i : Fin n) : c i ≠ 1 := by
  intro h1
  obtain ⟨W, hW1, f, hf⟩ := hW.2.2.2.2.2.1 i
  have hne := (twSep_final C.k C.L C.A l (Set.range lab) (towHyp C hl _ hW.2.2.1)).1 W ⟨lab i, ⟨i, rfl⟩, hW1⟩
  apply hne
  rw [cuspSubgroup_eq_bot_of_eq_one π c i h1, Subgroup.smul_bot] at hf
  exact (Subgroup.map_eq_bot_iff_of_injective _ al.injective).1 hf

end CuspGeneratorNontrivial
end G
end PadicSections
