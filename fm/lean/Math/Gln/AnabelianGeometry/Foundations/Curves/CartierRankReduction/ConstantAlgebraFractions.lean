import Mathlib

noncomputable section

namespace PadicSections.G.Mv

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]

def ConstantExtensionSubalgebra (F₀ : Subfield F) (L : IntermediateField K Ω) : Subalgebra F₀ F :=
  Algebra.adjoin F₀ (algebraMap Ω F '' (L : Set Ω))

def IsConstantCombination (F₀ : Subfield F) (L : IntermediateField K Ω) (x : F) : Prop :=
  ∃ (n : ℕ) (f : Fin n → F) (c : Fin n → Ω), (∀ i, f i ∈ F₀) ∧ (∀ i, c i ∈ L) ∧
    x = ∑ i, algebraMap Ω F (c i) * f i

theorem isConstantCombination_of_mem_constantExtensionSubalgebra {F₀ : Subfield F} {L : IntermediateField K Ω} {x : F}
    (hx : x ∈ ConstantExtensionSubalgebra F₀ L) : IsConstantCombination F₀ L x := by
  classical
  let G : Set F := algebraMap Ω F '' (L : Set Ω)
  have heT : x ∈ Subalgebra.toSubmodule (Algebra.adjoin F₀ G) := hx
  rw [Algebra.adjoin_eq_span] at heT
  have hG : (Submonoid.closure G : Set F) ⊆ G := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem z hz => exact hz
    | one => exact ⟨1, L.one_mem, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' * b', L.mul_mem ha' hb', map_mul _ _ _⟩
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 heT
  choose c hc hcg using fun i => hG (g i).2
  refine ⟨n, fun i => (f i : F), c, fun i => (f i).2, hc, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcg i, Algebra.smul_def, mul_comm]
  rfl

theorem exists_frac_constantExtensionSubalgebra {F₀ : Subfield F} {L : IntermediateField K Ω} {x : F}
    (hx : x ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap Ω F '' (L : Set Ω))) :
    ∃ a ∈ ConstantExtensionSubalgebra F₀ L, ∃ b ∈ ConstantExtensionSubalgebra F₀ L, b ≠ 0 ∧ x * b = a := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hle : Subring.closure ((F₀ : Set F) ∪ algebraMap Ω F '' (L : Set Ω)) ≤
      (ConstantExtensionSubalgebra F₀ L).toSubring := by
    rw [Subring.closure_le]
    rintro w (hw | hw)
    · exact (ConstantExtensionSubalgebra F₀ L).algebraMap_mem (⟨w, hw⟩ : F₀)
    · exact Algebra.subset_adjoin hw
  by_cases h0 : z = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [h0, div_zero, zero_mul]
  · exact ⟨y, hle hy, z, hle hz, h0, div_mul_cancel₀ y h0⟩

end PadicSections.G.Mv
