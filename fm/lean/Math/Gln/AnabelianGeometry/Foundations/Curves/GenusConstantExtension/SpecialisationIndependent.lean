import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_linearMap_dual_of_linearIndependent {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (v : Fin d → V) (hv : LinearIndependent K v) :
    ∃ g : V →ₗ[K] (Fin d → K), ∀ i i', g (v i) i' = if i = i' then 1 else 0 := by
  classical
  let f : Submodule.span K (Set.range v) →ₗ[K] (Fin d → K) :=
    (Finsupp.lcoeFun : (Fin d →₀ K) →ₗ[K] (Fin d → K)).comp hv.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun i i' => ?_⟩
  have hmem : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  have h1 : g (v i) = f ⟨v i, hmem⟩ := by
    rw [← hg]; rfl
  rw [h1]
  simp only [f, LinearMap.coe_comp, Function.comp_apply, hv.repr_eq_single i ⟨v i, hmem⟩ rfl,
    Finsupp.lcoeFun_apply, Finsupp.single_apply]

theorem linearIndependent_specialised_rows {K L J : Type} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (s : Finset J) (a : Fin d → J → K) (b : J → Fin d → K)
    (hab : ∀ i i', ∑ j ∈ s, a i j * b j i' = if i = i' then 1 else 0)
    (β : J → L) (hβ : LinearIndependent K β) :
    LinearIndependent K (fun i => ∑ j ∈ s, a i j • β j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro κ hκ i'
  have h1 : ∑ j ∈ s, (∑ i, κ i * a i j) • β j = 0 := by
    rw [← hκ]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 := (linearIndependent_iff'.1 hβ) s (fun j => ∑ i, κ i * a i j) h1
  calc κ i' = ∑ i, κ i * (if i = i' then 1 else 0) := by simp
    _ = ∑ i, κ i * ∑ j ∈ s, a i j * b j i' := by simp only [hab]
    _ = ∑ j ∈ s, (∑ i, κ i * a i j) * b j i' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun j hj => by rw [h2 j hj, zero_mul]

end G
end PadicSections
