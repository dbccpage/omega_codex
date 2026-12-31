import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.PowerLowerBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem powerNormLossBound_holds : PowerNormLossBound := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB y n
  have := periodRing_nontrivial D
  have := D.uf.2.2.2
  have h1 : ‖(1 : R)‖ = 1 := le_antisymm (by simpa using periodRing_norm_integral_le_one D 1) (one_le_norm_one R)
  have hw0 := norm_uniformiser_pos D
  have hw1 := norm_uniformiser_lt_one D
  have hpw : ∀ (x : R) (i : ℕ), ‖x ^ i‖ ≤ ‖x‖ ^ i := by
    intro x i
    induction i with
    | zero => simp [h1]
    | succ i ih => rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (by gcongr)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h1]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hy : y = 0
  · subst hy; simp
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hwn : ‖(ϖ : ℂ_[l])‖ ^ (n + 1) ≤ 1 := pow_le_one₀ hw0.le hw1.le
  set ε := ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖y‖ / 2 with hεd
  have hε : 0 < ε := by positivity
  have hεr : ε < ‖y‖ := by rw [hεd]; nlinarith
  obtain ⟨a, ha, c, hyc⟩ := (D.nr y).2.2 ε hε
  set z := D.al c * a with hzd
  have hyz : ‖y - z‖ < ‖y‖ := hyc.trans_lt hεr
  have hzr : ‖z‖ = ‖y‖ := by
    apply le_antisymm
    · have e : z = y + (z - y) := by ring
      calc ‖z‖ = ‖y + (z - y)‖ := by rw [← e]
        _ ≤ max ‖y‖ ‖z - y‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = ‖y‖ := max_eq_left (by rw [norm_sub_rev]; exact hyz.le)
    · by_contra hc
      rw [not_le] at hc
      have e : y = z + (y - z) := by ring
      have := IsUltrametricDist.norm_add_le_max z (y - z)
      rw [← e] at this
      have := max_lt hc hyz
      linarith
  have hzn : ‖z‖ = ‖(c : ℂ_[l])‖ * ‖a‖ := norm_scalarMap_mul D c a
  have ha0 : a ≠ 0 := by
    intro h; rw [hzd, h, mul_zero, norm_zero] at hzr; linarith
  have hc0 : 0 < ‖(c : ℂ_[l])‖ := by
    rcases (norm_nonneg (c : ℂ_[l])).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, hzr] at hzn; linarith
  have hcore : ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖a‖ ^ (n + 1) < ‖a ^ (n + 1)‖ :=
    uniformiser_pow_mul_norm_pow_lt_norm_pow D te hB ⟨a, ha⟩ ha0 (n + 1) (Nat.succ_pos n)
  have hzpow : ‖z ^ (n + 1)‖ = ‖(c : ℂ_[l])‖ ^ (n + 1) * ‖a ^ (n + 1)‖ := by
    rw [hzd, mul_pow, ← map_pow, norm_scalarMap_mul]
    simp [norm_pow]
  have hzbig : ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖y‖ ^ (n + 1) < ‖z ^ (n + 1)‖ := by
    rw [hzpow, ← hzr, hzn, mul_pow]
    calc ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * (‖(c : ℂ_[l])‖ ^ (n + 1) * ‖a‖ ^ (n + 1))
        = ‖(c : ℂ_[l])‖ ^ (n + 1) * (‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖a‖ ^ (n + 1)) := by ring
      _ < ‖(c : ℂ_[l])‖ ^ (n + 1) * ‖a ^ (n + 1)‖ := mul_lt_mul_of_pos_left hcore (pow_pos hc0 _)
  have hdiff : ‖z ^ (n + 1) - y ^ (n + 1)‖ ≤ ‖y‖ ^ n * ε := by
    rw [← geom_sum₂_mul z y (n + 1)]
    refine (norm_mul_le _ _).trans ?_
    have hs : ‖∑ i ∈ Finset.range (n + 1), z ^ i * y ^ (n + 1 - 1 - i)‖ ≤ ‖y‖ ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      calc ‖z ^ i * y ^ (n + 1 - 1 - i)‖ ≤ ‖z ^ i‖ * ‖y ^ (n + 1 - 1 - i)‖ := norm_mul_le _ _
        _ ≤ ‖y‖ ^ i * ‖y‖ ^ (n + 1 - 1 - i) := by
          gcongr
          · exact (hpw z i).trans (by rw [hzr])
          · exact hpw y _
        _ = ‖y‖ ^ n := by rw [← pow_add]; congr 1; omega
    exact mul_le_mul hs (by rw [norm_sub_rev]; exact hyc) (norm_nonneg _) (by positivity)
  have hsm : ‖y‖ ^ n * ε < ‖z ^ (n + 1)‖ := by
    have e : ‖y‖ ^ n * ε = ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖y‖ ^ (n + 1) / 2 := by rw [hεd]; ring
    have hp : 0 < ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖y‖ ^ (n + 1) := by positivity
    rw [e]; linarith
  have hfin : ‖z ^ (n + 1)‖ ≤ ‖y ^ (n + 1)‖ := by
    have e : z ^ (n + 1) = y ^ (n + 1) + (z ^ (n + 1) - y ^ (n + 1)) := by ring
    have h3 := IsUltrametricDist.norm_add_le_max (y ^ (n + 1)) (z ^ (n + 1) - y ^ (n + 1))
    rw [← e] at h3
    rcases le_max_iff.1 h3 with h | h
    · exact h
    · linarith
  linarith
end PadicSections.G.LocalCurveModels
