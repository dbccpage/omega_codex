import Mathlib

namespace PadicSections
namespace G
namespace CoordinateSeparation

open Module

variable {K Ω M ι : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup M] [Module Ω M]
  {b : ι → M} (hb : LinearIndependent Ω b)

def FbG (L : IntermediateField K Ω) : Set M :=
  {x | ∃ h : x ∈ Submodule.span Ω (Set.range b), ∀ i, hb.repr ⟨x, h⟩ i ∈ L}

theorem add_mem_FbG {L : IntermediateField K Ω} {x y : M} (hx : x ∈ FbG hb L) (hy : y ∈ FbG hb L) :
    x + y ∈ FbG hb L := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  refine ⟨Submodule.add_mem _ h1 h3, fun i => ?_⟩
  have : (⟨x + y, Submodule.add_mem _ h1 h3⟩ : Submodule.span Ω (Set.range b)) = ⟨x, h1⟩ + ⟨y, h3⟩ := rfl
  rw [this, map_add, Finsupp.add_apply]
  exact L.add_mem (h2 i) (h4 i)

theorem smul_mem_FbG {L : IntermediateField K Ω} {x : M} (c : Ω) (hc : c ∈ L) (hx : x ∈ FbG hb L) :
    c • x ∈ FbG hb L := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨Submodule.smul_mem _ c h1, fun i => ?_⟩
  have : (⟨c • x, Submodule.smul_mem _ c h1⟩ : Submodule.span Ω (Set.range b)) = c • ⟨x, h1⟩ := rfl
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact L.mul_mem hc (h2 i)

theorem zero_mem_FbG (L : IntermediateField K Ω) : (0 : M) ∈ FbG hb L := by
  refine ⟨Submodule.zero_mem _, fun i => ?_⟩
  have : (⟨0, Submodule.zero_mem _⟩ : Submodule.span Ω (Set.range b)) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]
  exact L.zero_mem

noncomputable def coordinateFunctional₂ (U : Submodule Ω M) (hU : U ≤ Submodule.span Ω (Set.range b)) (i : ι) :
    Dual Ω U :=
  (Finsupp.lapply i) ∘ₗ hb.repr ∘ₗ Submodule.inclusion hU

theorem crd_apply_eq_repr (U : Submodule Ω M) (hU : U ≤ Submodule.span Ω (Set.range b)) (i : ι) (u : U) :
    coordinateFunctional₂ hb U hU i u = hb.repr ⟨u, hU u.2⟩ i := rfl

theorem eq_zero_of_crd_eq_zero (U : Submodule Ω M) (hU : U ≤ Submodule.span Ω (Set.range b)) (u : U)
    (h : ∀ i, coordinateFunctional₂ hb U hU i u = 0) : u = 0 := by
  have h0 : hb.repr ⟨u, hU u.2⟩ = 0 := Finsupp.ext h
  have h1 := hb.linearCombination_repr ⟨u, hU u.2⟩
  rw [h0, map_zero] at h1
  exact Subtype.ext h1.symm

end CoordinateSeparation
end G
end PadicSections
