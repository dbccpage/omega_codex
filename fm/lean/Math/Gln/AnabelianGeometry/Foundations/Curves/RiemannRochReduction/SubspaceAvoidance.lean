import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem exists_coeffs_avoiding_subspaces {K Ω F : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup F]
    [Module Ω F] (k' : IntermediateField K Ω) [Infinite k'] {n : ℕ} (v : Fin n → F) {ι : Type}
    [Finite ι] (H : ι → Submodule Ω F)
    (hH : ∀ i, ∃ z ∈ Submodule.span Ω (Set.range v), z ∉ H i) :
    ∃ c : Fin n → Ω, (∀ j, c j ∈ k') ∧ ∀ i, ∑ j, c j • v j ∉ H i := by
  let p : ι → Submodule k' (Fin n → k') := fun i =>
    { carrier := {l | ∑ j, ((l j : k') : Ω) • v j ∈ H i}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, IntermediateField.coe_add, add_smul,
          Finset.sum_add_distrib] at ha hb ⊢
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul,
          mul_smul] at ha ⊢
        rw [← Finset.smul_sum]
        exact Submodule.smul_mem _ _ ha }
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i htop
    obtain ⟨z, hz, hzH⟩ := hH i
    apply hzH
    have hv : ∀ j, v j ∈ H i := by
      intro j
      have hmem : (Pi.single j 1 : Fin n → k') ∈ p i := by rw [htop]; trivial
      change ∑ j', (((Pi.single j 1 : Fin n → k') j' : k') : Ω) • v j' ∈ H i at hmem
      have e : ∑ j', (((Pi.single j 1 : Fin n → k') j' : k') : Ω) • v j' = v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
      rwa [e] at hmem
    exact (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hv j)) hz
  obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨fun j => (l j : Ω), fun j => (l j).2, fun i => hl i⟩

end PadicSections.G.Mv
