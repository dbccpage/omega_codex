import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Statements


universe v' w'

namespace PadicSections

theorem limit : ConjugateOfConjugateModFiltration.{v', w'} := by
  intro F _ _ _ _ S hS hcl hbot G _ α hα c hc
  let C : ℕ → Set F := fun m => {f | ∀ g, tw α c f g ∈ S m}
  have hCcl : ∀ m, IsClosed (C m) := by
    intro m
    have : C m = ⋂ g, (fun f => tw α c f g) ⁻¹' (S m : Set F) := by
      ext f; simp [C]
    rw [this]
    refine isClosed_iInter fun g => (hcl m).preimage ?_
    unfold tw
    exact (continuous_inv.mul continuous_const).mul (hα g)
  have hCsub : ∀ m, C (m + 1) ⊆ C m := fun m f hf g => hS (Nat.le_succ m) (hf g)
  have hCne : ∀ m, (C m).Nonempty := fun m => hc m
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCsub
    hCne (hCcl 0).isCompact hCcl
  refine ⟨f, fun g => ?_⟩
  rw [Set.mem_iInter] at hf
  have : tw α c f g ∈ ⨅ m, S m := Subgroup.mem_iInf.mpr fun m => hf m g
  rwa [hbot, Subgroup.mem_bot] at this

end PadicSections
