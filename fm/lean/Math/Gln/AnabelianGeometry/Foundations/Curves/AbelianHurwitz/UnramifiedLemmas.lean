import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuation_algebraMap_eq_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (t : L) (ht : t ≠ 0) (hint : IsIntegral K t) :
    ∃ a : K, a ≠ 0 ∧ ∃ e : ℕ, 1 ≤ e ∧ A.valuation (algebraMap K L a) = A.valuation t ^ e := by
  classical
  set p := minpoly K t with hp
  set g : ℕ → L := fun i => algebraMap K L (p.coeff i) * t ^ i with hg
  set S := (Finset.range (p.natDegree + 1)).filter (fun i => p.coeff i ≠ 0) with hS
  have hsum : ∑ i ∈ S, g i = 0 := by
    rw [Finset.sum_filter_of_ne]
    · have h0 := minpoly.aeval K t
      rw [Polynomial.aeval_eq_sum_range] at h0
      simpa [g, Algebra.smul_def] using h0
    · intro i _ hi h
      apply hi
      simp [g, h]
  have hmon : p.Monic := minpoly.monic hint
  have hSne : S.Nonempty := ⟨p.natDegree, by
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, by rw [hmon.coeff_natDegree]; exact one_ne_zero⟩⟩
  have hvt : A.valuation t ≠ 0 := by simpa using ht
  have hg0 : ∀ i ∈ S, A.valuation (g i) ≠ 0 := by
    intro i hi
    have hc : p.coeff i ≠ 0 := (Finset.mem_filter.1 hi).2
    simp only [g, map_mul, map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ hvt)
    simpa using hc
  by_contra H
  push_neg at H
  have inj : ∀ i ∈ S, ∀ j ∈ S, i < j → A.valuation (g i) ≠ A.valuation (g j) := by
    intro i hi j hj hij hv
    have hci : p.coeff i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hcj : p.coeff j ≠ 0 := (Finset.mem_filter.1 hj).2
    apply H (p.coeff i / p.coeff j) (div_ne_zero hci hcj) (j - i) (by omega)
    simp only [g, map_mul, map_pow] at hv
    have hpow : A.valuation t ^ j = A.valuation t ^ i * A.valuation t ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hv
    have hTi : A.valuation t ^ i ≠ 0 := pow_ne_zero _ hvt
    have hb : A.valuation (algebraMap K L (p.coeff j)) ≠ 0 := by simpa using hcj
    rw [map_div₀, map_div₀, div_eq_iff hb]
    apply mul_right_cancel₀ hTi
    rw [hv]
    ac_rfl
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun i => A.valuation (g i)) hSne
  have key := Valuation.map_sum_eq_of_lt (v := A.valuation) hj (f := g) (fun i hi => by
    have hiS := (Finset.mem_sdiff.1 hi).1
    have hij : i ≠ j := by simpa using (Finset.mem_sdiff.1 hi).2
    refine lt_of_le_of_ne (hmax i hiS) ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact inj i hiS j hj h
    · exact fun e => inj j hj i hiS h e.symm)
  rw [hsum, map_zero] at key
  exact hg0 j hj key.symm

end G
end PadicSections
