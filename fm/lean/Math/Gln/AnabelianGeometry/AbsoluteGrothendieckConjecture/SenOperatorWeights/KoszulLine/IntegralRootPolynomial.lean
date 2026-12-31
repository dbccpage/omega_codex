import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.EulerOperator

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Module.End K V)

theorem k1_aeval_mem (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (P : K[X]) {x : V} (hx : x ∈ S) :
    aeval A P x ∈ S := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C, Module.algebraMap_end_apply]; exact S.smul_mem _ hx
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply]; exact S.add_mem hP hQ
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, Module.End.mul_apply, aeval_X]
    exact hA _ ih

theorem k1_aeval_sub (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (P : K[X]) {y : V} {k : K}
    (hy : A y - k • y ∈ S) : aeval A P y - P.eval k • y ∈ S := by
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := k)
  have h := congrArg (fun Z => aeval A Z y) hQ
  simp only [mul_comm (X - C k) Q, map_sub, map_mul, aeval_C, aeval_X, LinearMap.sub_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply] at h
  rw [h, ← map_sub]
  exact k1_aeval_mem A S hA Q hy

noncomputable def integerRootPolynomial (K : Type) [Field K] (s : Finset ℤ) : K[X] := ∏ u ∈ s, (X - C (u : K))

theorem eval_integerRootPolynomial_ne_zero [CharZero K] (s : Finset ℤ) (k : ℤ) (hk : k ∉ s) : (integerRootPolynomial K s).eval (k : K) ≠ 0 := by
  rw [integerRootPolynomial, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun u hu h => hk ?_
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Int.cast_inj] at h
  exact h ▸ hu

theorem aeval_integerRootPolynomial_insert (s : Finset ℤ) (k : ℤ) (hk : k ∉ s) (y : V) :
    aeval A (integerRootPolynomial K (insert k s)) y = A (aeval A (integerRootPolynomial K s) y) - (k : K) • aeval A (integerRootPolynomial K s) y := by
  rw [integerRootPolynomial, Finset.prod_insert hk, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, integerRootPolynomial]

theorem k1_step [CharZero K] (S S' : Submodule K V) (hS : S' ≤ S) (hA : ∀ x ∈ S, A x ∈ S) (s : Finset ℤ)
    {y : V} {k : ℤ} (hy : A y - (k : K) • y ∈ S) (hP : aeval A (integerRootPolynomial K s) y ∈ S') :
    ∃ y', y' - y ∈ S ∧ A y' - (k : K) • y' ∈ S' := by
  by_cases hk : k ∈ s
  · have hk' := Finset.notMem_erase k s
    have he := eval_integerRootPolynomial_ne_zero (K := K) _ k hk'
    rw [← Finset.insert_erase hk, aeval_integerRootPolynomial_insert A _ k hk'] at hP
    refine ⟨((integerRootPolynomial K (s.erase k)).eval (k : K))⁻¹ • aeval A (integerRootPolynomial K (s.erase k)) y, ?_, ?_⟩
    · have h := S.smul_mem ((integerRootPolynomial K (s.erase k)).eval (k : K))⁻¹ (k1_aeval_sub A S hA (integerRootPolynomial K (s.erase k)) hy)
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ he, one_smul] at h
    · rw [map_smul, smul_comm, ← smul_sub]
      exact S'.smul_mem _ hP
  · refine ⟨0, ?_, by simp⟩
    have h := S.sub_mem (hS hP) (k1_aeval_sub A S hA (integerRootPolynomial K s) hy)
    rw [sub_sub_cancel] at h
    rw [zero_sub]
    exact S.neg_mem ((S.smul_mem_iff (eval_integerRootPolynomial_ne_zero s k hk)).mp h)

theorem aeval_integerRootPolynomial_mem_mono (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) {s t : Finset ℤ} (hst : s ⊆ t) {y : V}
    (hy : aeval A (integerRootPolynomial K s) y ∈ S) : aeval A (integerRootPolynomial K t) y ∈ S := by
  rw [integerRootPolynomial, ← Finset.prod_sdiff hst, map_mul, Module.End.mul_apply]
  exact k1_aeval_mem A S hA _ hy

def k1_Kl (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) : Submodule K V where
  carrier := {y | ∃ s : Finset ℤ, aeval A (integerRootPolynomial K s) y ∈ S}
  zero_mem' := ⟨∅, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, ?_⟩
    rw [map_add]
    exact S.add_mem (aeval_integerRootPolynomial_mem_mono A S hA Finset.subset_union_left hs) (aeval_integerRootPolynomial_mem_mono A S hA Finset.subset_union_right ht)
  smul_mem' := by
    rintro c x ⟨s, hs⟩
    exact ⟨s, by rw [map_smul]; exact S.smul_mem _ hs⟩

theorem k1_Kl_shift (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (B : Module.End K V) (a : ℤ)
    (hB : ∀ x ∈ S, B x ∈ S) (hc : ∀ x, A (B x) = B (A x) + (a : K) • B x) {y : V} (hy : y ∈ k1_Kl A S hA) :
    B y ∈ k1_Kl A S hA := by
  obtain ⟨s, hs⟩ := hy
  have key : ∀ t : Finset ℤ, aeval A (integerRootPolynomial K (t.image (· + a))) (B y) = B (aeval A (integerRootPolynomial K t) y) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [integerRootPolynomial]
    | insert u t hu ih =>
      rw [Finset.image_insert, aeval_integerRootPolynomial_insert A _ _ (by simpa using hu), aeval_integerRootPolynomial_insert A _ _ hu, ih, hc, map_sub,
        map_smul]
      push_cast
      rw [add_smul]
      abel
  exact ⟨s.image (· + a), by rw [key]; exact hB _ hs⟩

theorem aeval_integerRootPolynomial_toFinset (l : List ℤ) (hl : l.Nodup) (y : V) :
    aeval A (integerRootPolynomial K l.toFinset) y = l.foldr (fun (w : ℤ) x => A x - (w : K) • x) y := by
  induction l with
  | nil => simp [integerRootPolynomial]
  | cons u l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, aeval_integerRootPolynomial_insert A _ _ (by simpa using hl.1), ih hl.2, List.foldr_cons]

end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
