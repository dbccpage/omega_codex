import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TraceSurjective
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.condResLow

section newton
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem nat_le_one (n : ℕ) : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n

theorem pow_sub_one_le {v : K} (hv : ‖v‖ ≤ 1) (m : ℕ) : ‖v ^ m - 1‖ ≤ ‖v - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : v ^ (m + 1) - 1 = v * (v ^ m - 1) + (v - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc ‖v‖ * ‖v ^ m - 1‖ ≤ 1 * ‖v - 1‖ := mul_le_mul hv ih (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem binom {v h : K} (hv : ‖v‖ ≤ 1) (hh : ‖h‖ ≤ 1) (n : ℕ) :
    ‖(v + h) ^ (n + 1) - v ^ (n + 1) - ((n + 1 : ℕ) : K) * v ^ n * h‖ ≤ ‖h‖ ^ 2 := by
  have hvh : ‖v + h‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv hh)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (v + h) ^ (n + 1 + 1) - v ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : K) * v ^ (n + 1) * h =
        (v + h) * ((v + h) ^ (n + 1) - v ^ (n + 1) - ((n + 1 : ℕ) : K) * v ^ n * h) +
          ((n + 1 : ℕ) : K) * v ^ n * h ^ 2 := by push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖v + h‖ * _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul hvh ih (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have a1 := nat_le_one (K := K) (n + 1)
      have a2 : ‖v‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
      calc ‖((n + 1 : ℕ) : K)‖ * ‖v‖ ^ n * ‖h‖ ^ 2 ≤ 1 * 1 * ‖h‖ ^ 2 := by gcongr
        _ = _ := by ring

def rs (γ : K) (d : ℕ) : ℕ → K
  | 0 => 1
  | k + 1 => rs γ d k + (γ - rs γ d k ^ d) / d

theorem rootIteration_norm_bounds {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) {γ : K} {q ε : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1)
    (hε : ε ≤ q * ‖(d : K)‖ ^ 2) (hr : ε / ‖(d : K)‖ ≤ q) (hγ : ‖γ - 1‖ ≤ ε) (k : ℕ) :
    ‖rs γ d k - 1‖ ≤ ε / ‖(d : K)‖ ∧ ‖γ - rs γ d k ^ d‖ ≤ q ^ k * ε := by
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans hγ
  have r0 : 0 ≤ ε / ‖(d : K)‖ := div_nonneg ε0 hdn.le
  induction k with
  | zero =>
    refine ⟨by simp [rs]; positivity, by simpa [rs, ← norm_neg (γ - 1)] using hγ⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    set v := rs γ d k
    set E := γ - v ^ d
    set h := E / d
    have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq
    have hh : ‖h‖ ≤ q ^ k * ε / ‖(d : K)‖ := by
      rw [norm_div]; exact div_le_div_of_nonneg_right h2 hdn.le
    have hh1 : ‖h‖ ≤ ε / ‖(d : K)‖ := hh.trans (div_le_div_of_nonneg_right (by nlinarith) hdn.le)
    have hv1' : ‖v - 1‖ ≤ 1 := h1.trans (hr.trans hq)
    have hv1 : ‖v‖ ≤ 1 := by
      have : v = (v - 1) + 1 := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv1' (by simp))
    set D := ‖(d : K)‖ with hD
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hb := binom hv1 (hh1.trans (hr.trans hq)) m
    have hE : ((m + 1 : ℕ) : K) * v ^ m * h = v ^ m * E := by
      simp only [h]; field_simp
    have hpn := pow_sub_one_le hv1 m
    refine ⟨?_, ?_⟩
    · show ‖v + h - 1‖ ≤ _
      rw [add_sub_right_comm]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hh1)
    · show ‖γ - (v + h) ^ (m + 1)‖ ≤ _
      have e : γ - (v + h) ^ (m + 1) = (1 - v ^ m) * E -
          ((v + h) ^ (m + 1) - v ^ (m + 1) - ((m + 1 : ℕ) : K) * v ^ m * h) := by
        rw [hE]; simp only [E]; ring
      rw [e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      refine max_le ?_ (hb.trans ?_)
      · rw [norm_mul, ← norm_neg, neg_sub]
        calc ‖v ^ m - 1‖ * ‖E‖ ≤ (ε / D) * (q ^ k * ε) :=
              mul_le_mul (hpn.trans h1) h2 (norm_nonneg _) r0
          _ ≤ q * (q ^ k * ε) := mul_le_mul_of_nonneg_right hr (by positivity)
          _ = _ := by ring
      · have a1 : ε / D ^ 2 ≤ q := div_le_of_le_mul₀ (by positivity) hq0 hε
        have a2 : (q ^ k) ^ 2 ≤ q ^ k := by nlinarith [pow_nonneg hq0 k]
        have a3 : 0 ≤ ε / D ^ 2 := by positivity
        calc ‖h‖ ^ 2 ≤ (q ^ k * ε / D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
          _ = (q ^ k) ^ 2 * (ε / D ^ 2) * ε := by field_simp
          _ ≤ q ^ k * (ε / D ^ 2) * ε := by gcongr
          _ ≤ q ^ k * q * ε := by gcongr
          _ = _ := by ring

theorem root_ex [CompleteSpace K] {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) {γ : K} {q ε : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1) (hε : ε ≤ q * ‖(d : K)‖ ^ 2) (hr : ε / ‖(d : K)‖ ≤ q) (hγ : ‖γ - 1‖ ≤ ε) :
    ∃ v : K, ‖v - 1‖ ≤ ε / ‖(d : K)‖ ∧ v ^ d = γ := by
  have inv := rootIteration_norm_bounds hd hdK hq0 hq.le hε hr hγ
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  have hcs : CauchySeq (rs γ d) := cauchySeq_of_le_geometric q (ε / ‖(d : K)‖) hq fun k => by
    rw [dist_comm, dist_eq_norm]
    show ‖rs γ d k + (γ - rs γ d k ^ d) / d - rs γ d k‖ ≤ _
    rw [add_sub_cancel_left, norm_div, div_le_iff₀ hdn]
    calc ‖γ - rs γ d k ^ d‖ ≤ q ^ k * ε := (inv k).2
      _ = ε / ‖(d : K)‖ * q ^ k * ‖(d : K)‖ := by field_simp
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨v, le_of_tendsto ((hv.sub_const 1).norm) (Eventually.of_forall fun k => (inv k).1), ?_⟩
  have t1 : Tendsto (fun k => rs γ d k ^ d) atTop (𝓝 (v ^ d)) := hv.pow d
  have t2 : Tendsto (fun k => rs γ d k ^ d) atTop (𝓝 γ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun k => q ^ k * ε) (fun _ => norm_nonneg _)
      (fun k => by rw [← norm_neg, neg_sub]; exact (inv k).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ε
  exact tendsto_nhds_unique t1 t2
end newton

end ArtinGaloisProofs.condResLow
