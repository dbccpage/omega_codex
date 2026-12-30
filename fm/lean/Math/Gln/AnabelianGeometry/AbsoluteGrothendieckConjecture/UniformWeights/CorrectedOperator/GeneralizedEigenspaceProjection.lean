import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.IntegralRootPolynomial

namespace AbsoluteGrothendieck.UniformWeights.CorrectedOperator
open Polynomial AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Module.End K V)

noncomputable def lb_B (w : ℤ) : Module.End K V := aeval A (X - C (w : K))

theorem lb_B_apply (w : ℤ) (x : V) : lb_B A w x = A x - (w : K) • x := by
  rw [lb_B, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]

theorem lb_B_mem (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (w : ℤ) {x : V} (hx : x ∈ S) : lb_B A w x ∈ S :=
  k1_aeval_mem A S hA _ hx

theorem exists_bezout_X_sub_C_sq [CharZero K] (s : Finset ℤ) (w : ℤ) : ∃ (a c Q : K[X]) (t : Finset ℤ), s ⊆ t ∧
    integerRootPolynomial K t = (X - C (w : K)) * Q ∧ a * Q + c * (X - C (w : K)) ^ 2 = 1 := by
  have h1 : IsCoprime (X - C (w : K)) (integerRootPolynomial K (s.erase w)) := by
    rw [(irreducible_X_sub_C (w : K)).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact eval_integerRootPolynomial_ne_zero (s.erase w) w (Finset.notMem_erase w s)
  obtain ⟨a, c, h⟩ := (h1.pow_left (m := 2)).symm
  exact ⟨a, c, _, insert w (s.erase w), Finset.subset_insert_iff.mpr subset_rfl,
    by rw [integerRootPolynomial, Finset.prod_insert (Finset.notMem_erase w s), integerRootPolynomial], h⟩

theorem lb_step [CharZero K] (S S' Z : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (hA' : ∀ x ∈ S', A x ∈ S')
    (hZ : ∀ x ∈ Z, A x ∈ Z) (s : Finset ℤ) (w : ℤ) {e : V} (hn : lb_B A w e ∈ Z)
    (h2 : lb_B A w (lb_B A w e) ∈ S) (hP : aeval A (integerRootPolynomial K s) (lb_B A w e) ∈ S') :
    ∃ z, z ∈ Z ∧ z ∈ S ∧ lb_B A w (lb_B A w (e - z)) ∈ S' := by
  obtain ⟨a, c, Q, t, hst, ht, hb⟩ := exists_bezout_X_sub_C_sq (K := K) s w
  refine ⟨aeval A c (lb_B A w (lb_B A w e)), k1_aeval_mem A Z hZ _ (lb_B_mem A Z hZ w hn),
    k1_aeval_mem A S hA _ h2, ?_⟩
  have h3 := k1_aeval_mem A S' hA' a (aeval_integerRootPolynomial_mem_mono A S' hA' hst hP)
  have h4 : (X - C (w : K)) * ((X - C (w : K)) * (1 - c * ((X - C (w : K)) * (X - C (w : K))))) =
      a * (integerRootPolynomial K t * (X - C (w : K))) := by
    rw [ht]
    linear_combination (-(X - C (w : K)) ^ 2) * hb
  have h5 := congrArg (fun P => aeval A P e) h4
  simp only [map_mul, Module.End.mul_apply] at h5
  have h6 : aeval A (1 - c * ((X - C (w : K)) * (X - C (w : K)))) e =
      e - aeval A c (aeval A (X - C (w : K)) (aeval A (X - C (w : K)) e)) := by
    generalize (X - C (w : K)) = Y
    rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply]
  rw [h6] at h5
  unfold lb_B at h3 ⊢
  rw [h5]
  exact h3

theorem lb_sq [CharZero K] (S : Submodule K V) (hA : ∀ x ∈ S, A x ∈ S) (s : Finset ℤ) (w : ℤ) {x : V}
    (h2 : lb_B A w (lb_B A w x) ∈ S) (hP : aeval A (integerRootPolynomial K s) x ∈ S) : lb_B A w x ∈ S := by
  obtain ⟨a, c, Q, t, hst, ht, hb⟩ := exists_bezout_X_sub_C_sq (K := K) s w
  have h3 := add_mem (k1_aeval_mem A S hA a (aeval_integerRootPolynomial_mem_mono A S hA hst hP))
    (k1_aeval_mem A S hA (c * (X - C (w : K))) h2)
  have h4 : (X - C (w : K)) = a * integerRootPolynomial K t + (c * (X - C (w : K))) * ((X - C (w : K)) * (X - C (w : K))) := by
    rw [ht]
    linear_combination (-(X - C (w : K))) * hb
  have h5 := congrArg (fun P => aeval A P x) h4
  simp only [map_add, LinearMap.add_apply, map_mul (aeval A) a, map_mul (aeval A) (c * (X - C (w : K))),
    map_mul (aeval A) (X - C (w : K)), Module.End.mul_apply] at h5
  unfold lb_B at h3 ⊢
  rw [h5]
  exact h3

end AbsoluteGrothendieck.UniformWeights.CorrectedOperator
