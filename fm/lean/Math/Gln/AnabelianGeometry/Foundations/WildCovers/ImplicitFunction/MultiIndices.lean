import Mathlib

open Filter Topology

namespace PadicSections
namespace Y

noncomputable def WordMultiIndex {h : ℕ} (x : Σ n : ℕ, (Fin n → Fin h)) : Fin h →₀ ℕ :=
  ∑ k, Finsupp.single (x.2 k) 1

theorem wordMultiIndex_apply {h : ℕ} (x : Σ n : ℕ, (Fin n → Fin h)) (j : Fin h) :
    WordMultiIndex x j = (Finset.univ.filter fun k => x.2 k = j).card := by
  simp [WordMultiIndex, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem wordMultiIndex_deg {h : ℕ} (x : Σ n : ℕ, (Fin n → Fin h)) :
    ((WordMultiIndex x).sum fun _ n => n) = x.1 := by
  unfold WordMultiIndex
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

theorem prod_eq_prod_pow_wordMultiIndex {h : ℕ} {R : Type*} [CommMonoid R] (x : Σ n : ℕ, (Fin n → Fin h))
    (y : Fin h → R) : ∏ k, y (x.2 k) = ∏ j, y j ^ WordMultiIndex x j := by
  rw [← Finset.prod_fiberwise Finset.univ x.2 (fun k => y (x.2 k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [wordMultiIndex_apply, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]

theorem finite_setOf_word_length_le (h N : ℕ) : {x : Σ n : ℕ, (Fin n → Fin h) | x.1 ≤ N}.Finite := by
  have hs : {x : Σ n : ℕ, (Fin n → Fin h) | x.1 ≤ N} ⊆ ⋃ n ∈ Finset.range (N + 1),
      Set.range (fun r : Fin n → Fin h => (⟨n, r⟩ : Σ n : ℕ, (Fin n → Fin h))) := by
    rintro ⟨n, r⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range]
    exact ⟨n, by omega, r, rfl⟩
  exact (Set.Finite.biUnion (Finset.range (N + 1)).finite_toSet
    fun n _ => Set.finite_range _).subset hs

theorem multilinear_apply_diag_eq_sum_single {𝕜 : Type*} [NontriviallyNormedField 𝕜] {h n : ℕ}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => Fin h → 𝕜) 𝕜) (y : Fin h → 𝕜) :
    f (fun _ => y) = ∑ r : Fin n → Fin h, f (fun k => Pi.single (r k) 1) * ∏ k, y (r k) := by
  have hy : (fun _ : Fin n => y) = fun _ => ∑ j, y j • (Pi.single j 1 : Fin h → 𝕜) := by
    funext _ i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ (c := fun k => y (r k))
    (m := fun k => (Pi.single (r k) 1 : Fin h → 𝕜)), smul_eq_mul, mul_comm]

theorem finite_multiIndex_degree_le (h N : ℕ) : {α : Fin h →₀ ℕ | (α.sum fun _ n => n) ≤ N}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).subset ?_
  intro α hα
  simp only [Set.mem_ofPred_eq] at hα
  rw [Set.mem_Iic, Finsupp.le_def]
  intro j
  rw [show (Finsupp.equivFunOnFinite.symm fun _ : Fin h => N) j = N from rfl]
  refine le_trans ?_ hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end Y
end PadicSections
