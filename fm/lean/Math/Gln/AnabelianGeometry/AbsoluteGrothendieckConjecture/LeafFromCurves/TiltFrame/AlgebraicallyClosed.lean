import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.RootFromApproximations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.ApproximatePowerRoots

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open Polynomial

noncomputable section

theorem ac_monic_int_root {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [IsAlgClosed K] {E : Type} [NontriviallyNormedField E]
    [IsUltrametricDist E] [CompleteSpace E] [CharP E p] [PerfectRing E p] (T : Tilt p K E)
    (Q : E[X]) (hm : Q.Monic) (hd : Q.natDegree ≠ 0) (hQ : ∀ i : ℕ, ‖Q.coeff i‖ ≤ 1) :
    ∃ e : E, Q.eval e = 0 := by
  refine ac_root_of_approx Q hm hd fun ε hε => ?_
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  obtain ⟨x, hx1, hx⟩ := ac_approx T Q hm hd hQ n
  refine ⟨x ^ p ^ n, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1, lt_of_le_of_lt hx (lt_of_le_of_lt ?_ hn)⟩
  exact pow_le_pow_of_le_one (by positivity) hp1.le (Nat.lt_pow_self hp.out.one_lt : n < p ^ n).le

theorem tiltIsAlgClosed_holds (p : ℕ) [Fact p.Prime] : TiltIsAlgClosed p := by
  intro K _ _ _ _ _ E _ _ _ _ _ T
  refine IsAlgClosed.of_exists_root _ fun f hfm hfi => ?_
  have hd : f.natDegree ≠ 0 := (Irreducible.natDegree_pos hfi).ne'
  set C0 : ℝ := 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ with hC0
  have hC1 : 1 ≤ C0 := by
    have : 0 ≤ ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm E C0
  have hc1 : 1 < ‖c‖ := lt_of_le_of_lt hC1 hc
  have hc0 : c ≠ 0 := norm_pos_iff.1 (lt_trans one_pos hc1)
  set s : E := c⁻¹ with hs
  have hs1 : ‖s‖ ≤ 1 := by rw [hs, norm_inv]; exact inv_le_one_of_one_le₀ hc1.le
  have hQm : (f.scaleRoots s).Monic := (monic_scaleRoots_iff s).2 hfm
  have hQd : (f.scaleRoots s).natDegree ≠ 0 := by rw [natDegree_scaleRoots]; exact hd
  have hQc : ∀ i : ℕ, ‖(f.scaleRoots s).coeff i‖ ≤ 1 := by
    intro i
    rw [coeff_scaleRoots, norm_mul, norm_pow]
    rcases lt_trichotomy i f.natDegree with h | h | h
    · have h1 : ‖f.coeff i‖ ≤ C0 := by
        have := Finset.single_le_sum (f := fun j => ‖f.coeff j‖) (fun j _ => norm_nonneg _)
          (Finset.mem_range.2 h)
        linarith
      have h2 : ‖s‖ ^ (f.natDegree - i) ≤ ‖s‖ :=
        pow_le_of_le_one (norm_nonneg _) hs1 (by omega)
      calc ‖f.coeff i‖ * ‖s‖ ^ (f.natDegree - i) ≤ ‖c‖ * ‖s‖ :=
            mul_le_mul (h1.trans hc.le) h2 (by positivity) (norm_nonneg _)
        _ = 1 := by rw [hs, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc0)]
    · rw [h, hfm.coeff_natDegree, Nat.sub_self]; simp
    · rw [coeff_eq_zero_of_natDegree_lt h]; simp
  obtain ⟨y, hy⟩ := ac_monic_int_root T _ hQm hQd hQc
  refine ⟨c * y, ?_⟩
  have h := scaleRoots_eval_mul f (c * y) s
  rw [show s * (c * y) = y by rw [hs, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul], hy] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hc0))

end

end AbsoluteGrothendieck.TiltCurvesLeaf
