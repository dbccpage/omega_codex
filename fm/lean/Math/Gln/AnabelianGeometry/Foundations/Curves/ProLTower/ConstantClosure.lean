import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace ConstantClosureFixed

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def cl (F₀ : Subfield F) (C : Finset k) : Subfield F :=
  Subfield.closure ((algebraMap k F) '' (C : Set k) ∪ (F₀ : Set F))

theorem cl_mono (F₀ : Subfield F) {C C' : Finset k} (h : C ⊆ C') : cl F₀ C ≤ cl F₀ C' := by
  apply Subfield.closure_mono
  apply Set.union_subset_union_left
  exact Set.image_mono (by exact_mod_cast h)

def clU (F₀ : Subfield F) : Subfield F where
  carrier := {x | ∃ C : Finset k, x ∈ cl F₀ C}
  zero_mem' := ⟨∅, zero_mem _⟩
  one_mem' := ⟨∅, one_mem _⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C ∪ C', add_mem (cl_mono F₀ Finset.subset_union_left hC)
      (cl_mono F₀ Finset.subset_union_right hC')⟩
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C ∪ C', mul_mem (cl_mono F₀ Finset.subset_union_left hC)
      (cl_mono F₀ Finset.subset_union_right hC')⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    exact ⟨C, neg_mem hC⟩
  inv_mem' := by
    rintro a ⟨C, hC⟩
    exact ⟨C, inv_mem hC⟩

theorem fin_cst (F₀ : Subfield F)
    (h : Subfield.closure (Set.range (algebraMap k F) ∪ (F₀ : Set F)) = ⊤) (x : F) :
    ∃ C : Finset k, x ∈ cl F₀ C := by
  have hle : Subfield.closure (Set.range (algebraMap k F) ∪ (F₀ : Set F)) ≤ clU (k := k) F₀ := by
    rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · exact ⟨{c}, Subfield.subset_closure (Or.inl ⟨c, by simp, rfl⟩)⟩
    · exact ⟨∅, Subfield.subset_closure (Or.inr hy)⟩
  rw [h] at hle
  exact hle (Subfield.mem_top x)

theorem fin_cst_set (F₀ : Subfield F)
    (h : Subfield.closure (Set.range (algebraMap k F) ∪ (F₀ : Set F)) = ⊤) (s : Finset F) :
    ∃ C : Finset k, ∀ x ∈ s, x ∈ cl F₀ C := by
  choose C hC using fin_cst F₀ h
  refine ⟨s.biUnion C, fun x hx => cl_mono F₀ ?_ (hC x)⟩
  exact Finset.subset_biUnion_of_mem C hx

theorem fix_cl {R : Type} [Field R] (F₀ : Subfield F) (C : Finset k) (f g : F →+* R)
    (h0 : ∀ x ∈ F₀, f x = g x) (hc : ∀ c ∈ C, f (algebraMap k F c) = g (algebraMap k F c)) :
    ∀ x ∈ cl F₀ C, f x = g x := by
  intro x hx
  have hle : cl F₀ C ≤ RingHom.eqLocusField f g := by
    rw [cl, Subfield.closure_le]
    rintro y (⟨c, hcm, rfl⟩ | hy)
    · exact hc c hcm
    · exact h0 y hy
  exact hle hx

end ConstantClosureFixed

end PadicSections.G.Mv
