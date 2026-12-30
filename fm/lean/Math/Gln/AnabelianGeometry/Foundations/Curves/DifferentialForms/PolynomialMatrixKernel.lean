import Mathlib

noncomputable section
namespace PadicSections
namespace G
open Polynomial Matrix

theorem exists_mulVec_eq_zero_coeff_zero_ne_of_natDegree {k : Type} [Field k] {m n : ℕ} (M : Matrix (Fin m) (Fin n) k[X]) :
    ∀ N : ℕ, ∀ w : Fin n → k[X], ∑ i, (w i).natDegree = N → w ≠ 0 → M *ᵥ w = 0 →
      ∃ w' : Fin n → k[X], (∃ i, (w' i).coeff 0 ≠ 0) ∧ M *ᵥ w' = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hN hw hMw
  by_cases h : ∃ i, (w i).coeff 0 ≠ 0
  · exact ⟨w, h, hMw⟩
  push Not at h
  have hd : ∀ i, X ∣ w i := fun i => Polynomial.X_dvd_iff.2 (h i)
  choose q hq using hd
  have hwq : w = (X : k[X]) • q := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i]
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hw
    rw [hwq, smul_zero]
  have hMq : M *ᵥ q = 0 := by
    have h1 : (X : k[X]) • (M *ᵥ q) = 0 := by rw [← Matrix.mulVec_smul, ← hwq, hMw]
    funext i
    have h2 := congrFun h1 i
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_left X_ne_zero
  have hlt : ∑ i, (q i).natDegree < N := by
    rw [← hN]
    obtain ⟨i0, hi0⟩ : ∃ i, q i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hq0 (funext hc)
    apply Finset.sum_lt_sum
    · intro i _
      rw [hq i]
      by_cases hqi : q i = 0
      · rw [hqi, mul_zero]
      · rw [natDegree_X_mul hqi]
        omega
    · exact ⟨i0, Finset.mem_univ _, by rw [hq i0, natDegree_X_mul hi0]; omega⟩
  exact ih _ hlt q rfl hq0 hMq

theorem exists_polynomial_kernel_of_infinite_eval_kernel {k : Type} [Field k] {m n : ℕ} (M : Matrix (Fin m) (Fin n) k[X])
    (hS : {a : k | ∃ v : Fin n → k, v ≠ 0 ∧ (M.map (evalRingHom a)) *ᵥ v = 0}.Infinite) :
    ∃ w : Fin n → k[X], (∃ i, (w i).coeff 0 ≠ 0) ∧ M *ᵥ w = 0 := by
  classical
  let L := FractionRing k[X]
  let ML : Matrix (Fin m) (Fin n) L := M.map (algebraMap k[X] L)
  have hinj : Function.Injective (algebraMap k[X] L) := IsFractionRing.injective _ _
  by_cases hker : LinearMap.ker (Matrix.toLin' ML) = ⊥
  · exfalso
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    let PL := LinearMap.toMatrix' g
    have hPM : PL * ML = 1 := by
      rw [← LinearMap.toMatrix'_toLin' ML, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X])
      (fun p : Fin n × Fin m => PL p.1 p.2)
    choose P hP using fun (i : Fin n) (r : Fin m) => hd (i, r)
    let Pm : Matrix (Fin n) (Fin m) k[X] := fun i r => P i r
    have hPMd : Pm * M = Matrix.diagonal (fun _ => (d : k[X])) := by
      apply Matrix.map_injective hinj
      beta_reduce
      rw [Matrix.map_mul]
      have h1 : Pm.map (algebraMap k[X] L) = (algebraMap k[X] L d) • PL := by
        ext i r
        rw [Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
        exact hP i r
      rw [h1, Matrix.smul_mul, hPM, Matrix.diagonal_map (map_zero _)]
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hd0 : (d : k[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero d
    apply hS
    refine (Polynomial.finite_setOfPred_isRoot hd0).subset ?_
    rintro a ⟨v, hv, hMv⟩
    have h1 : (Pm.map (evalRingHom a)) *ᵥ ((M.map (evalRingHom a)) *ᵥ v) =
        ((d : k[X]).eval a) • v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hPMd, Matrix.diagonal_map (map_zero _)]
      funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hMv, Matrix.mulVec_zero] at h1
    show (d : k[X]).IsRoot a
    by_contra hne
    apply hv
    exact (smul_eq_zero.1 h1.symm).resolve_left hne
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) v
    choose w hw using hd
    have hdL : algebraMap k[X] L d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    have hw0 : w ≠ 0 := by
      intro h
      apply hv0
      funext i
      have h2 := hw i
      rw [h, Pi.zero_apply, map_zero, Algebra.smul_def] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hdL
    have hv' : ML *ᵥ v = 0 := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
      exact hv
    have hMw : M *ᵥ w = 0 := by
      funext r
      apply hinj
      rw [RingHom.map_mulVec, Pi.zero_apply, map_zero]
      have h3 : (algebraMap k[X] L) ∘ w = (d : k[X]) • v := by
        funext i
        exact hw i
      rw [h3, Matrix.mulVec_smul, hv', smul_zero, Pi.zero_apply]
    exact exists_mulVec_eq_zero_coeff_zero_ne_of_natDegree M _ w rfl hw0 hMw

end G
end PadicSections
