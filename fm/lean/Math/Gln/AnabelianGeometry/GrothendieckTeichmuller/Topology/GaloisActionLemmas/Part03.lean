import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem exists_injective_range_eq_of_finite (S : Set ℂ) (hS : S.Finite) :
    ∃ (n : ℕ) (a : Fin n → ℂ), Function.Injective a ∧ Set.range a = S := by
  have : Finite S := hS.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  refine ⟨n, fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), ?_⟩
  ext z; constructor
  · rintro ⟨i, rfl⟩; exact (e.symm i).2
  · intro hz; exact ⟨e ⟨z, hz⟩, by simp⟩

theorem galoisAlgebraFact1Implication_holds : galoisActionStatement3 := by
  intro hFr S hS u
  obtain ⟨n, a, ainj, rfl⟩ := exists_injective_range_eq_of_finite S hS
  obtain ⟨c, hc, -, hcl, -⟩ := hFr n ⟨a, ainj⟩ u
  have hγ : ∀ i, ∃ γ : Path u u, cls γ = c i := fun i => (hc i).1
  choose γ hγ using hγ
  refine ⟨n, γ, ?_⟩
  have hrange : (Set.range fun i => cls (γ i)) = Set.range c := by
    congr 1; funext i; exact hγ i
  rw [hrange]
  unfold ProfiniteFundamentalGroup
  congr 1
  rw [← hcl, Subgroup.closure_eq]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
