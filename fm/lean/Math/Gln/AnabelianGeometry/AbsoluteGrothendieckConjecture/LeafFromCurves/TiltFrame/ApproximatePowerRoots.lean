import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.ApproximateRoots

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

theorem ac_approx [IsAlgClosed K] [CharP E p] [PerfectRing E p] (T : Tilt p K E) (Q : E[X])
    (hm : Q.Monic) (hd : Q.natDegree ≠ 0) (hQ : ∀ i : ℕ, ‖Q.coeff i‖ ≤ 1) (n : ℕ) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖Q.eval (x ^ p ^ n)‖ ≤ (p : ℝ)⁻¹ ^ p ^ n := by
  classical
  set φ := iterateFrobeniusEquiv E p n with hφ
  set R := Q.map (φ.symm : E →+* E) with hR
  set d := Q.natDegree with hdd
  have hRd : R.natDegree = d := natDegree_map _
  have hRc : ∀ i : ℕ, R.coeff i ^ p ^ n = Q.coeff i := by
    intro i
    rw [hR, coeff_map, ← iterateFrobeniusEquiv_def E p n]
    exact φ.apply_symm_apply _
  have hRn : ∀ i : ℕ, ‖R.coeff i‖ ≤ 1 := by
    intro i
    have h := hQ i
    rw [← hRc i, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 h
  have hR1 : R.coeff d = 1 := by
    rw [hR, coeff_map, hm.coeff_natDegree, map_one]
  set S : K[X] := ∑ i ∈ Finset.range (d + 1), C (T.sharp (R.coeff i)) * X ^ i with hS
  have hSd : S.coeff d = 1 := by
    rw [hS, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [hR1]
  have hdeg : S.degree ≠ 0 := by
    intro h
    have h1 := natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h)
    have h2 : d ≤ S.natDegree := le_natDegree_of_ne_zero (by rw [hSd]; exact one_ne_zero)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root S hdeg
  have hyS : ∑ i ∈ Finset.range (d + 1), T.sharp (R.coeff i) * y ^ i = 0 := by
    have := hy.eq_zero
    rw [hS, eval_finsetSum] at this
    simpa using this
  have hy1 : ‖y‖ ≤ 1 := by
    refine ac_root_le d (fun i => T.sharp (R.coeff i)) (fun i => by rw [T.sharp_norm]; exact hRn i)
      y hd ?_
    rw [Finset.sum_range_succ, hR1, map_one, one_mul] at hyS
    rw [add_comm]; exact hyS
  obtain ⟨x, hx⟩ := T.sharp_surj y
  have hx1 : ‖x‖ ≤ 1 := by rw [← T.sharp_norm, hx]; exact hy1
  refine ⟨x, hx1, ?_⟩
  have hev : R.eval x = ∑ i ∈ Finset.range (d + 1), R.coeff i * x ^ i :=
    eval_eq_sum_range' (by omega) x
  have hsh : ‖T.sharp (R.eval x)‖ ≤ (p : ℝ)⁻¹ := by
    have hb : ∀ i ∈ Finset.range (d + 1), ‖R.coeff i * x ^ i‖ ≤ 1 := by
      intro i _
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hRn i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx1)
    have h := ac_sharp_sum T (Finset.range (d + 1)) (fun i => R.coeff i * x ^ i) hb
    have h2 : ∑ i ∈ Finset.range (d + 1), T.sharp (R.coeff i * x ^ i) = 0 := by
      simp only [map_mul, map_pow, hx]; exact hyS
    rw [h2, sub_zero, ← hev] at h
    exact h
  have hQR : Q.eval (x ^ p ^ n) = R.eval x ^ p ^ n := by
    have h1 : R.eval x ^ p ^ n = (φ : E →+* E) (R.eval x) := (iterateFrobeniusEquiv_def E p n _).symm
    have h2 : R.map (φ : E →+* E) = Q := by
      rw [hR, Polynomial.map_map]
      ext i
      simp
    rw [h1, ← eval₂_hom, ← eval_map, h2]
    rfl
  rw [hQR, norm_pow, ← T.sharp_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hsh _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
