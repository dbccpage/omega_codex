import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem exists_combination_eq_of_span {K Ω M : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup M]
    [Module Ω M] {T : Type} [Fintype T] (L : IntermediateField K Ω) (W : Set M)
    (ψ : M →ₗ[Ω] (T → Ω)) (hW : ∀ y, ∃ z ∈ Submodule.span Ω W, ψ z = y)
    (hWL : ∀ x ∈ W, ∀ t, ψ x t ∈ L) (y : T → L) :
    ∃ (n : ℕ) (c : Fin n → L) (x : Fin n → M), (∀ j, x j ∈ W) ∧
      ψ (∑ j, (c j : Ω) • x j) = fun t => (y t : Ω) := by
  let v : W → (T → L) := fun x t => ⟨ψ x t, hWL x.1 x.2 t⟩
  let Q : Submodule L (T → L) := Submodule.span L (Set.range v)
  have hQ : Q = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfQ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    let lam : T → L := fun t => f (fun j => if t = j then 1 else 0)
    have hfv : ∀ w : T → L, f w = ∑ t, w t * lam t := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      rfl
    let g : (T → Ω) →ₗ[Ω] Ω := ∑ t, ((lam t : L) : Ω) • LinearMap.proj t
    have hg : ∀ z, g z = ∑ t, z t * (lam t : Ω) := by
      intro z
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hgW : ∀ x ∈ W, g (ψ x) = 0 := by
      intro x hx
      have h1 : f (v ⟨x, hx⟩) = 0 := by
        have : f (v ⟨x, hx⟩) ∈ Q.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
        rw [hfQ] at this
        exact (Submodule.mem_bot L).1 this
      rw [hfv] at h1
      rw [hg]
      have h2 := congrArg (fun z : L => (z : Ω)) h1
      simpa [v] using h2
    have hgs : ∀ z ∈ Submodule.span Ω W, g (ψ z) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact hgW x hx
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    apply hf0
    apply LinearMap.ext
    intro w
    rw [hfv, LinearMap.zero_apply]
    have hlam : ∀ t, lam t = 0 := by
      intro t
      obtain ⟨z, hz, hzy⟩ := hW (fun j => if t = j then 1 else 0)
      have := hgs z hz
      rw [hzy, hg] at this
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at this
      exact_mod_cast this
    simp [hlam]
  have hy : y ∈ Q := by rw [hQ]; trivial
  obtain ⟨n, c, z, hz⟩ := Submodule.mem_span_set'.1 hy
  choose x hx using fun j => (z j).2
  refine ⟨n, c, fun j => (x j).1, fun j => (x j).2, ?_⟩
  rw [map_sum]
  funext t
  have ht := congrFun hz t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [← ht]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hx j]

end PadicSections.G.Mv
