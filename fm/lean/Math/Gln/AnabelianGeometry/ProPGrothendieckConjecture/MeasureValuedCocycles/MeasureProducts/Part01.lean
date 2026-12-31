import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem free_pair_kernel_generation : FreePairKernelGeneration := by
  intro p _ P _ _ _ A
  set H := Subgroup.closure (Set.range fun t => A.Y t 1) with hH
  have nrm : ∀ (a : Multiplicative ℤ_[p]), ∀ k ∈ H.topologicalClosure, A.x a * k * (A.x a)⁻¹ ∈ H.topologicalClosure := by
    intro a
    have : H.topologicalClosure ≤ H.topologicalClosure.comap (MulAut.conj (A.x a)).toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ ?_ ?_
      · rw [hH, Subgroup.closure_le]
        rintro _ ⟨t, rfl⟩
        refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨toAdd a + t, ?_⟩)
        simp [FreePair₂.Y, ofAdd_add, mul_assoc]
      · refine (Subgroup.isClosed_topologicalClosure H).preimage (f := fun k => A.x a * k * (A.x a)⁻¹) ?_
        fun_prop
    exact fun k hk => this hk
  let S : Subgroup P :=
    { carrier := {g | g * (A.x (A.ex g))⁻¹ ∈ H.topologicalClosure}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => by
        have := mul_mem hg (nrm (A.ex g) _ hh)
        simpa [mul_assoc] using this
      inv_mem' := fun {g} hg => by
        have := nrm (A.ex g)⁻¹ _ (inv_mem hg)
        simpa [mul_assoc] using this }
  have cl : IsClosed (S : Set P) := by
    refine (Subgroup.isClosed_topologicalClosure H).preimage (f := fun g => g * (A.x (A.ex g))⁻¹) ?_
    fun_prop
  have le : Subgroup.closure {A.x (ofAdd 1), A.y (ofAdd 1)} ≤ S := by
    rw [Subgroup.closure_le]
    rintro a (rfl | rfl)
    · change _ * _ ∈ H.topologicalClosure
      simp [A.xx]
    · change _ * _ ∈ H.topologicalClosure
      refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨0, ?_⟩)
      simp [A.xy, FreePair₂.Y]
  intro g hg
  have h1 : g ∈ (S : Set P) := cl.closure_subset_iff.2 le (A.gen g)
  have h2 : A.ex g = 1 := hg
  have h3 : g * (A.x (A.ex g))⁻¹ ∈ H.topologicalClosure := h1
  rw [h2, map_one, inv_one, mul_one] at h3
  exact h3
end ProPGrothendieck.MeasureValuedCocycles
