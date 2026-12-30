import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

variable {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem coe_conjNormal_ker (π : E →* G) (e : E) (x : π.ker) : ((MulAut.conjNormal e x : π.ker) : E) = e * x * e⁻¹ :=
  MulAut.conjNormal_apply e x

def cuspGroupNormalizer (π : E →* G) (c : Fin n → π.ker) (i : Fin n) : Subgroup E where
  carrier := {e | ∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i ↔ MulAut.conjNormal e x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i}
  one_mem' := fun x => by simp
  mul_mem' := fun {a b} ha hb x => by
    rw [hb x, ha (MulAut.conjNormal b x), map_mul, MulAut.mul_apply]
  inv_mem' := fun {a} ha x => by
    have h := ha (MulAut.conjNormal a⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h
    exact h.symm

theorem mem_cuspGroupNormalizer_iff (π : E →* G) (c : Fin n → π.ker) (i : Fin n) (e : E) :
    e ∈ cuspGroupNormalizer π c i ↔ ∀ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i,
      MulAut.conjNormal e z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i ∧ MulAut.conjNormal e⁻¹ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i := by
  constructor
  · intro h z hz
    exact ⟨(h z).1 hz, ((cuspGroupNormalizer π c i).inv_mem h z).1 hz⟩
  · intro h x
    refine ⟨fun hx => (h x hx).1, fun hx => ?_⟩
    have := (h _ hx).2
    rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at this

theorem mem_cuspGroup_of_mem_cuspGroupNormalizer (π : E →* G) (c : Fin n → π.ker) (i : Fin n)
    (hmal : ∀ f : π.ker, ∀ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i, z ≠ 1 → f * z * f⁻¹ ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i → f ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i)
    (hne : ∃ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i, z ≠ 1) (f : π.ker) (hf : (f : E) ∈ cuspGroupNormalizer π c i) :
    f ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i := by
  obtain ⟨z, hz, h1⟩ := hne
  refine hmal f z hz h1 ?_
  have h := (hf z).1 hz
  have heq : MulAut.conjNormal (f : E) z = f * z * f⁻¹ := Subtype.ext (by rw [coe_conjNormal_ker]; simp)
  rwa [heq] at h

end PadicSections.G.Kal
