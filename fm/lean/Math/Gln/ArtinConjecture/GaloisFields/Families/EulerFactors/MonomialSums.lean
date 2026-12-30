import Mathlib
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
set_option maxHeartbeats 800000

def MonomialOrbitSum {K : Type} [Field K] {N : ℕ} (W : Finset (Equiv.Perm (Fin N))) (α : Fin N → K) (m : Fin N → ℤ) : K :=
  ∑ s ∈ W, ∏ j, α (s j) ^ m j

def ind {N : ℕ} (T : Finset (Fin N)) : Fin N → ℤ := fun j => if j ∈ T then 1 else 0

def esymmOnSubset {K : Type} [Field K] {N : ℕ} (J : Finset (Fin N)) (k : ℕ) (α : Fin N → K) : K :=
  ∑ T ∈ J.powersetCard k, ∏ j ∈ T, α j

lemma prod_ind {K : Type} [Field K] {N : ℕ} (α : Fin N → K) (s : Equiv.Perm (Fin N)) (T : Finset (Fin N)) :
    ∏ j, α (s j) ^ ind T j = ∏ i ∈ T.map s.toEmbedding, α i := by
  rw [Finset.prod_map]
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun j _ hj => by simp [ind, hj])]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [ind, hj]

lemma sum_prod_map_perm_eq_esymmOnSubset {K : Type} [Field K] {N : ℕ} (J : Finset (Fin N)) (k : ℕ) (α : Fin N → K) (s : Equiv.Perm (Fin N))
    (hs : ∀ j, s j ∈ J ↔ j ∈ J) :
    ∑ T ∈ J.powersetCard k, ∏ i ∈ T.map s.toEmbedding, α i = esymmOnSubset J k α := by
  unfold esymmOnSubset
  refine Finset.sum_nbij' (fun T => T.map s.toEmbedding) (fun T => T.map s.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT ⊢
    refine ⟨fun i hi => ?_, by simp [hT.2]⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (hs j).mpr (hT.1 hj)
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT ⊢
    refine ⟨fun i hi => ?_, by simp [hT.2]⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have := (hs (s.symm j)).mp (by simpa using hT.1 hj)
    simpa using this
  · intro T _; ext i; simp
  · intro T _; ext i; simp
  · intro T _; rfl

theorem esymmOnSubset_mul_monomialOrbitSum {K : Type} [Field K] {N : ℕ} (W : Finset (Equiv.Perm (Fin N))) (J : Finset (Fin N))
    (hJ : ∀ s ∈ W, ∀ j, s j ∈ J ↔ j ∈ J) (α : Fin N → K) (hα : ∀ j, α j ≠ 0) (k : ℕ) (m : Fin N → ℤ) :
    esymmOnSubset J k α * MonomialOrbitSum W α m = ∑ T ∈ J.powersetCard k, MonomialOrbitSum W α (m + ind T) := by
  unfold MonomialOrbitSum
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∀ T : Finset (Fin N), ∏ j, α (s j) ^ (m + ind T) j = (∏ j, α (s j) ^ m j) * ∏ i ∈ T.map s.toEmbedding, α i := by
    intro T
    rw [← prod_ind, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.add_apply, zpow_add₀ (hα _)]
  simp_rw [h1, ← Finset.mul_sum, sum_prod_map_perm_eq_esymmOnSubset J k α s (hJ s hs)]
  ring

end ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
