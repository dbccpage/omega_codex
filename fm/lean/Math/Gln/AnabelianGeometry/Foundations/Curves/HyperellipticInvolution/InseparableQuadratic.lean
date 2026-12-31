import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

namespace SquareMembership

theorem sq_mem {K F : Type} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (h2 : Module.finrank K F = 2) (hns : ¬ Algebra.IsSeparable K F) :
    (2 : F) = 0 ∧ ∀ f : F, f ^ 2 ∈ (algebraMap K F).range := by
  obtain ⟨θ, hθ⟩ : ∃ θ : F, ¬ IsSeparable K θ := by
    by_contra h
    push Not at h
    exact hns ⟨h⟩
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hirr := minpoly.irreducible hint
  have hder : derivative (minpoly K θ) = 0 := by
    by_contra h
    exact hθ ((separable_iff_derivative_ne_zero hirr).2 h)
  have hmon := minpoly.monic hint
  have hle : (minpoly K θ).natDegree ≤ 2 := h2 ▸ minpoly.natDegree_le θ
  have hpos : 0 < (minpoly K θ).natDegree := minpoly.natDegree_pos hint
  have hc0 : (derivative (minpoly K θ)).coeff 0 = 0 := by rw [hder, coeff_zero]
  have hc1 : (derivative (minpoly K θ)).coeff 1 = 0 := by rw [hder, coeff_zero]
  rw [coeff_derivative] at hc0 hc1
  have hd2 : (minpoly K θ).natDegree = 2 := by
    by_contra hne
    have hd1 : (minpoly K θ).natDegree = 1 := by omega
    have : (minpoly K θ).coeff 1 = 1 := by
      have := hmon.coeff_natDegree; rwa [hd1] at this
    rw [this] at hc0
    norm_num at hc0
  have hlead : (minpoly K θ).coeff 2 = 1 := by
    have := hmon.coeff_natDegree; rwa [hd2] at this
  rw [hlead] at hc1
  norm_num at hc0 hc1
  have h2K : (2 : K) = 0 := hc1
  have h2F : (2 : F) = 0 := by
    have := congrArg (algebraMap K F) h2K
    rwa [map_ofNat, map_zero] at this
  have hsq : θ ^ 2 = - algebraMap K F ((minpoly K θ).coeff 0) := by
    have h0 := minpoly.aeval K θ
    rw [aeval_eq_sum_range, hd2] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead, hc0] at h0
    simp only [zero_add, pow_zero, pow_one, Algebra.smul_def, mul_one, map_zero, map_one, zero_mul, one_mul, add_zero] at h0
    linear_combination h0
  have hnot : θ ∉ Set.range (algebraMap K F) := by
    rintro ⟨a, rfl⟩
    have := minpoly.eq_X_sub_C (A := K) F a
    rw [this, natDegree_X_sub_C] at hd2
    omega
  have hli : LinearIndependent K ![(1 : F), θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hst
      exact ⟨hst, rfl⟩
    · exfalso
      apply hnot
      refine ⟨-s / t, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      rw [map_div₀, map_neg]
      have htF : algebraMap K F t ≠ 0 := by simpa using ht
      field_simp
      linear_combination -hst
  refine ⟨h2F, fun f => ?_⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
  have hf : f = b.repr f 0 • (1 : F) + b.repr f 1 • θ := by
    conv_lhs => rw [← b.sum_repr f]
    rw [Fin.sum_univ_two]
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hf' : algebraMap K F (b.repr f 0) + algebraMap K F (b.repr f 1) * θ = f := by
    conv_rhs => rw [hf]
    simp [Algebra.smul_def]
  have key : ∀ a c : K, (algebraMap K F a + algebraMap K F c * θ) ^ 2 =
      algebraMap K F (a ^ 2 - c ^ 2 * (minpoly K θ).coeff 0) := by
    intro a c
    simp only [map_sub, map_pow, map_mul]
    linear_combination (algebraMap K F a * algebraMap K F c * θ) * h2F + (algebraMap K F c) ^ 2 * hsq
  exact ⟨_, (key _ _).symm.trans (by rw [hf'])⟩

end SquareMembership

end PadicSections.G.Mv
