import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace TowerConjugationContinuity

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_isOpen_subgroup_conj_mem (hAlg : Algebra.IsAlgebraic L A)
    (ph : twT k L A l S ≃+* twT k L A l S) (b : towerGaloisGroup₂ k L A l S → towerGaloisGroup₂ k L A l S)
    (hb : ∀ g', twIsConj ph (b g') g') (U : Subgroup (towerGaloisGroup₂ k L A l S))
    (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧ ∀ g' ∈ V, b g' ∈ U := by
  have hmem : (U : Set (towerGaloisGroup₂ k L A l S)) ∈ nhds (1 : towerGaloisGroup₂ k L A l S) := hU.mem_nhds U.one_mem
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L (twT k L A l S) _).1 hmem
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := L) (M := E)
  let F : IntermediateField L (twT k L A l S) :=
    IntermediateField.adjoin L ((fun x : E => ph (x : twT k L A l S)) '' (s : Set E))
  have hint : ∀ x ∈ (fun x : E => ph (x : twT k L A l S)) '' (s : Set E), IsIntegral L x := by
    intro x _
    have h1 : IsIntegral L ((x : A)) := (hAlg.isAlgebraic (x : A)).isIntegral
    exact (isIntegral_algHom_iff (IntermediateField.val (twT k L A l S))
      Subtype.val_injective).1 h1
  have : Finite ((fun x : E => ph (x : twT k L A l S)) '' (s : Set E)) :=
    (s.finite_toSet.image _).to_subtype
  have : FiniteDimensional L F := IntermediateField.finiteDimensional_adjoin hint
  refine ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen, fun g' hg' => hEU ?_⟩
  show b g' ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
  have hfix : ∀ y ∈ (s : Set E), b g' (y : twT k L A l S) = y := by
    intro y hy
    have h1 : g' (ph (y : twT k L A l S)) = ph y :=
      hg' _ (IntermediateField.subset_adjoin L _ ⟨y, hy, rfl⟩)
    have h2 := hb g' (ph (y : twT k L A l S))
    rw [h1] at h2
    have h3 := congrArg ph.symm h2
    simpa using h3.symm
  intro x hx
  have hxs : (⟨x, hx⟩ : E) ∈ Submodule.span L (s : Set E) := by rw [hs]; trivial
  have key : ∀ y : E, y ∈ Submodule.span L (s : Set E) → b g' (y : twT k L A l S) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hfix y hy
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy =>
      rw [IntermediateField.coe_smul, map_smul, hy]
  exact key ⟨x, hx⟩ hxs

end TowerConjugationContinuity
end G
end PadicSections
