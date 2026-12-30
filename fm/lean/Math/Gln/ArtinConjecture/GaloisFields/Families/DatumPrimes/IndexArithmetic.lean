import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.ConjugatePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (LieOverSamePlace)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma parity_split (U : Ultrafilter ℕ) (G : Set ℕ) (hG : G ∈ U) :
    ∃ S : Set ℕ, S ∈ U ∧ S ⊆ G ∧ (Sᶜ).Infinite := by
  rcases Ultrafilter.mem_or_compl_mem U {n | Even n} with he | ho
  · refine ⟨G ∩ {n | Even n}, U.inter_mem hG he, Set.inter_subset_left, ?_⟩
    refine Set.infinite_of_forall_exists_gt fun a => ⟨2 * a + 1, ?_, by omega⟩
    intro hm
    exact (Nat.not_even_iff_odd.2 ⟨a, rfl⟩) hm.2
  · refine ⟨G ∩ {n | Even n}ᶜ, U.inter_mem hG ho, Set.inter_subset_left, ?_⟩
    refine Set.infinite_of_forall_exists_gt fun a => ⟨2 * a + 2, ?_, by omega⟩
    intro hm
    exact hm.2 ⟨a + 1, by ring⟩

lemma eq_of_lin {r n n' i i' : ℕ} (hi : i < r) (hi' : i' < r) (h : r * n + i = r * n' + i') : n = n' ∧ i = i' := by
  have hr : 0 < r := by omega
  have h1 : (r * n + i) / r = n := by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hi, add_zero]
  have h2 : (r * n' + i') / r = n' := by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hi', add_zero]
  have h3 : (r * n + i) % r = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have h4 : (r * n' + i') % r = i' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  exact ⟨by rw [← h1, ← h2, h], by rw [← h3, ← h4, h]⟩

end ArtinGaloisProofs.F0K_dat
