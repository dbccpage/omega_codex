import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace Ideal

theorem sup_pow_add_le_pow_sup_pow_succ {R : Type*} [CommSemiring R] {I J : Ideal R} {i m : ℕ} :
    (I ⊔ J) ^ (i + m) ≤ I ^ i ⊔ J ^ (m + 1) := by
  rw [← add_eq_sup, add_pow, sum_eq_sup]
  refine Finset.sup_le fun j _ ↦ mul_le_left.trans ?_
  obtain le | lt := le_or_gt i j
  · exact mul_le_left.trans ((pow_le_pow_right le).trans le_sup_left)
  · exact mul_le_right.trans ((pow_le_pow_right (by omega)).trans le_sup_right)

theorem comap_pow_le_map_sup_ker_pow {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ε : B →ₐ[A] A) (I : Ideal A) (i m : ℕ) :
    I.comap ε ^ (i + m) ≤ (I ^ i).map (algebraMap A B) ⊔ RingHom.ker ε ^ (m + 1) := by
  have le : I.comap ε ≤ I.map (algebraMap A B) ⊔ RingHom.ker ε := fun b hb ↦
    Submodule.mem_sup.2 ⟨_, mem_map_of_mem _ hb, b - algebraMap A B (ε b), by simp, by simp⟩
  grw [le, sup_pow_add_le_pow_sup_pow_succ, Ideal.map_pow]

end Ideal

open Ideal in
theorem Subring.mem_of_forall_exists_mul_mem {A B : Type*} [CommRing A] [CommRing B]
    {ε : B →+* A} {S : Subring B} (onto : Function.Surjective (ε.comp S.subtype)) {n : ℕ}
    (ker_le : ∀ c ∈ RingHom.ker ε ^ n, c ∈ S) {b : B}
    (locally : ∀ 𝔭 : Ideal A, 𝔭.IsMaximal → ∃ s ∈ S, ε s ∉ 𝔭 ∧ s * b ∈ S) : b ∈ S := by
  let 𝔠 : Ideal S := (1 : Submodule S B).colon {b}
  have mem_iff (s : S) : s ∈ 𝔠 ↔ s * b ∈ S := by
    simp [𝔠, Submodule.mem_one, Subring.smul_def, Algebra.algebraMap_ofSubring]
  suffices 𝔠 = ⊤ by simpa [this] using mem_iff 1
  by_contra ne
  obtain ⟨𝔪, maximal, le⟩ := exists_le_maximal 𝔠 ne
  have kernel : RingHom.ker (ε.comp S.subtype) ≤ 𝔪 := fun c hc ↦
    maximal.isPrime.mem_of_pow_mem n <| le <| (mem_iff _).2 <|
      ker_le _ (mul_mem_right b _ (pow_mem_pow (x := c.1) hc n))
  obtain ⟨s, hs, notMem, mem⟩ := locally _ (IsMaximal.map_of_surjective_of_ker_le onto kernel)
  replace mem : ⟨s, hs⟩ ∈ 𝔪 := le ((mem_iff _).2 mem)
  exact notMem (mem_map_of_mem _ mem)
