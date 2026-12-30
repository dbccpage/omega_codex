import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.OrderViaUniformizer

noncomputable section
namespace PadicSections
namespace G

section Sum
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]

theorem aRes5H3_sum_le (v : Valuation R Γ) {ι : Type} (s : Finset ι) (w : ι → R)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i ≠ 0 → w j ≠ 0 → v (w i) ≠ v (w j)) :
    v (∑ i ∈ s, w i) ≤ 1 ↔ ∀ i ∈ s, v (w i) ≤ 1 := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨i, hi, hlt⟩ := hc
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun k => v (w k)) ⟨i, hi⟩
    have hj1 : 1 < v (w j) := lt_of_lt_of_le hlt (hmax i hi)
    have hwj : w j ≠ 0 := by
      intro h0; rw [h0, map_zero] at hj1; exact absurd hj1 (not_lt.2 zero_le)
    have hsum : v (∑ k ∈ s, w k) = v (w j) := by
      refine v.map_sum_eq_of_lt hj fun k hk => ?_
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
      by_cases hk0 : w k = 0
      · rw [hk0, map_zero]; exact lt_of_lt_of_le zero_lt_one hj1.le
      · exact lt_of_le_of_ne (hmax k hk.1) (hd k hk.1 j hj hk.2 hk0 hwj)
    rw [hsum] at h
    exact absurd hj1 (not_lt.2 h)
  · intro h
    exact v.map_sum_le h

end Sum

section Rep
variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem aRes5H3_rep {l : ℕ} (hl : 0 < l) {y : M} {f : L} (hy : y ^ l = algebraMap L M f)
    {a : M} (ha : a ∈ IntermediateField.adjoin L {y}) :
    ∃ (d : ℕ) (c : Fin d → L), d ≤ l ∧ a = ∑ i : Fin d, algebraMap L M (c i) * y ^ (i : ℕ) := by
  have hx : IsIntegral L y :=
    ⟨Polynomial.X ^ l - Polynomial.C f, Polynomial.monic_X_pow_sub_C f hl.ne', by simp [hy]⟩
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  have hdeg : (minpoly L y).natDegree ≤ l := by
    have h1 := minpoly.min L y (Polynomial.monic_X_pow_sub_C f hl.ne') (by simp [hy])
    have h2 := Polynomial.natDegree_le_natDegree h1
    rwa [Polynomial.natDegree_X_pow_sub_C] at h2
  refine ⟨pb.dim, fun i => pb.basis.repr ⟨a, ha⟩ i, hdeg, ?_⟩
  have hs := pb.basis.sum_repr ⟨a, ha⟩
  have := congrArg (fun z : IntermediateField.adjoin L {y} => (z : M)) hs
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
  refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [PowerBasis.coe_basis, Algebra.smul_def]
  simp [hpb]

end Rep

end G
end PadicSections
end
