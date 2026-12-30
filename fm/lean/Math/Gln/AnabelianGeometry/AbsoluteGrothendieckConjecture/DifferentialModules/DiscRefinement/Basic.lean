import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DenseValueGroup

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem loop_tri (a b c : CC) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have h := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

theorem loop_root_le (P : Polynomial CC) (hm : P.Monic) (hc : ∀ k, ‖P.coeff k‖ ≤ 1) (α : CC)
    (hα : P.IsRoot α) : ‖α‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hsum : P.eval α = α ^ P.natDegree + ∑ k ∈ Finset.range P.natDegree, P.coeff k * α ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  have hlt : ‖∑ k ∈ Finset.range P.natDegree, P.coeff k * α ^ k‖ < ‖α ^ P.natDegree‖ := by
    rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
    · rw [hd]; simp
    · rw [norm_pow]
      calc ‖∑ k ∈ Finset.range P.natDegree, P.coeff k * α ^ k‖ ≤ ‖α‖ ^ (P.natDegree - 1) := by
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun k hk => ?_)
            rw [norm_mul, norm_pow]
            have hk' : k ≤ P.natDegree - 1 := by rw [Finset.mem_range] at hk; omega
            calc ‖P.coeff k‖ * ‖α‖ ^ k ≤ 1 * ‖α‖ ^ (P.natDegree - 1) :=
                  mul_le_mul (hc k) (pow_le_pow_right₀ h.le hk') (by positivity) zero_le_one
              _ = ‖α‖ ^ (P.natDegree - 1) := one_mul _
        _ < ‖α‖ ^ P.natDegree := pow_lt_pow_right₀ h (by omega)
  have he : ‖P.eval α‖ = ‖α ^ P.natDegree‖ := by
    rw [hsum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  rw [hα.eq_zero, norm_zero, norm_pow] at he
  have : 0 < ‖α‖ ^ P.natDegree := pow_pos (by linarith) _
  linarith

theorem loop_norm_v (v : CC) (h : ‖v - 1‖ < 1) : ‖v‖ = 1 := by
  have hv : v = 1 + (v - 1) := by ring
  rw [hv, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one,
    max_eq_left h.le]

theorem loop_div_sub (σ : CC ≃+* CC) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (v : CC) (hv : ‖v‖ = 1) (a b : CC) :
    ‖σ a / v - σ b / v‖ = ‖a - b‖ := by
  rw [← sub_div, ← map_sub, norm_div, hσ, hv, div_one]

theorem loop_sep_sub (T : Finset CC) (c : ℝ) (hc : 0 ≤ c) :
    ∃ T2 ⊆ T, IsSeparatedPointSet T2 c ∧ ∀ p ∈ T, ∃ γ ∈ T2, ‖p - γ‖ ≤ c := by
  classical
  refine Finset.induction_on T ?_ ?_
  · exact ⟨∅, subset_refl _, fun x hx => by simp at hx, fun p hp => by simp at hp⟩
  · intro p T _ ih
    obtain ⟨T2, hs, hsep, hcov⟩ := ih
    by_cases hnear : ∃ γ ∈ T2, ‖p - γ‖ ≤ c
    · refine ⟨T2, hs.trans (Finset.subset_insert _ _), hsep, fun p' hp' => ?_⟩
      rcases Finset.mem_insert.1 hp' with h | h
      · rw [h]; exact hnear
      · exact hcov p' h
    · push Not at hnear
      refine ⟨insert p T2, Finset.insert_subset_insert _ hs, ?_, ?_⟩
      · intro x hx x' hx' hne
        rcases Finset.mem_insert.1 hx with h1 | h1 <;> rcases Finset.mem_insert.1 hx' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1]; exact hnear x' h2
        · rw [h2, norm_sub_rev]; exact hnear x h1
        · exact hsep x h1 x' h2 hne
      · intro p' hp'
        rcases Finset.mem_insert.1 hp' with h | h
        · exact ⟨p, Finset.mem_insert_self _ _, by rw [h, sub_self, norm_zero]; exact hc⟩
        · obtain ⟨γ, hγ, hd⟩ := hcov p' h
          exact ⟨γ, Finset.mem_insert_of_mem hγ, hd⟩

theorem loop_gap (Γ : Finset CC) (lam : ℝ) (h : IsSeparatedPointSet Γ lam) :
    ∃ b, lam < b ∧ ∀ x ∈ Γ, ∀ x' ∈ Γ, x ≠ x' → b ≤ ‖x - x'‖ := by
  classical
  set D := ((Γ ×ˢ Γ).filter (fun p => p.1 ≠ p.2)).image (fun p => ‖p.1 - p.2‖) with hD'
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, ?_, ?_⟩
    · have hm := Finset.min'_mem D hD
      obtain ⟨⟨x, x'⟩, hx, he⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_filter, Finset.mem_product] at hx
      rw [← he]; exact h x hx.1.1 x' hx.1.2 hx.2
    · intro x hx x' hx' hne
      apply Finset.min'_le
      rw [hD', Finset.mem_image]
      exact ⟨(x, x'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx'⟩, hne⟩, rfl⟩
  · refine ⟨lam + 1, by linarith, fun x hx x' hx' hne => absurd ⟨‖x - x'‖, ?_⟩ hD⟩
    rw [hD', Finset.mem_image]
    exact ⟨(x, x'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx'⟩, hne⟩, rfl⟩

theorem loop_shrink {μ0 : ℝ} {r m : ℕ} (S : Fam CC μ0 r m) (H : Set S.G) (hH : S.Op H) (T : Finset CC)
    (c : ℝ) (hc : 0 < c) : ∃ H', S.Op H' ∧ H' ⊆ H ∧ ∀ σ ∈ H', ∀ x ∈ T, ‖S.ac σ x / S.v σ - x‖ ≤ c := by
  classical
  refine Finset.induction_on T ?_ ?_
  · exact ⟨H, hH, subset_refl _, fun σ _ x hx => by simp at hx⟩
  · intro p T _ ih
    obtain ⟨H1, h1, hs, hp1⟩ := ih
    obtain ⟨H2, h2, hp2⟩ := S.ac_near p c hc
    refine ⟨H1 ∩ H2, S.Op_inter _ _ h1 h2, Set.inter_subset_left.trans hs, fun σ hσ x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]; exact hp2 σ hσ.2
    · exact hp1 σ hσ.1 x h

theorem loop_q (e ε : ℝ) (r : ℕ) (he : 0 < e) (he1 : e < 1) (hε : ε < 1) :
    ∃ q : ℝ, e < q ∧ q < 1 ∧ max ε e < q ^ r := by
  have ht : max ε e < 1 := max_lt hε he1
  have ht0 : e ≤ max ε e := le_max_right _ _
  set t := max ε e
  set δ := (1 - t) / (2 * ((r : ℝ) + 1)) with hδ
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key : δ * (2 * ((r : ℝ) + 1)) = 1 - t := div_mul_cancel₀ _ (by positivity)
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hb := one_add_mul_le_pow (a := -δ) (by nlinarith) r
  refine ⟨1 - δ, by nlinarith, by linarith, ?_⟩
  have : (1 + -δ) ^ r = (1 - δ) ^ r := by ring
  nlinarith

end
end AbsoluteGrothendieck.DifferentialModuleFamily
