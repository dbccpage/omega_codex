import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Additivity

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ}
variable {B : FormsClassesData io G h}

theorem levelVector_of_add_level (H : LevelVectorLimitHypotheses B) (e : Fin h → ℤ_[q]) (cs : ℕ → Fin h → ℂ_[q])
    (hcs : ∀ n, B.KeyAt e n (cs n)) : ∀ d k, B.KeyAt e k (cs (k + d)) := by
  intro d
  induction d with
  | zero => intro k; exact hcs k
  | succ d ih =>
    intro k
    have := ih (k + 1)
    rw [show k + 1 + d = k + (d + 1) by omega] at this
    exact levelVector_of_succ H this (hcs k)

theorem exists_levelVector_all_levels (H : LevelVectorLimitHypotheses B) (e : Fin h → ℤ_[q]) :
    ∃ p : Fin h → ℂ_[q], (∀ j, ‖p j‖ ≤ 1) ∧ ∀ m, B.KeyAt e m p := by
  choose cs hb hcs using H.2.2.1 e
  have hch := levelVector_of_add_level H e cs hcs
  have hd : ∀ k d j, ‖cs (k + d) j - cs k j‖ ≤ ‖(q : ℂ_[q])‖ ^ k := fun k d j =>
    H.2.2.2 e k _ _ (hb _) (hb k) (hch d k) (hcs k) j
  have hq := norm_prime_lt_one_padicComplex (q := q)
  have hlim : ∀ j, ∃ a : ℂ_[q], ∀ k, ‖a - cs k j‖ ≤ ‖(q : ℂ_[q])‖ ^ k := by
    intro j
    have hC : CauchySeq (fun n => cs n j) := by
      refine cauchySeq_of_le_geometric (‖(q : ℂ_[q])‖) 1 hq fun n => ?_
      rw [dist_eq_norm, norm_sub_rev, one_mul]
      exact hd n 1 j
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨a, fun k => ?_⟩
    have ht : Filter.Tendsto (fun n => ‖cs n j - cs k j‖) Filter.atTop (nhds ‖a - cs k j‖) :=
      (ha.sub_const _).norm
    refine le_of_tendsto ht (Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hd k d j
  choose p hp using hlim
  refine ⟨p, fun j => ?_, fun m => divisorLevelVector_of_norm_sub_le (hcs m) fun j => hp j m⟩
  have := hp j 0
  rw [pow_zero] at this
  calc ‖p j‖ = ‖(p j - cs 0 j) + cs 0 j‖ := by rw [sub_add_cancel]
    _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this (hb 0 j))

theorem eq_of_levelVector_all_levels (H : LevelVectorLimitHypotheses B) {e : Fin h → ℤ_[q]} {x y : Fin h → ℂ_[q]}
    (hx : ∀ m, B.KeyAt e m x) (hy : ∀ m, B.KeyAt e m y) (hyb : ∀ j, ‖y j‖ ≤ 1) : x = y := by
  have hq := norm_prime_lt_one_padicComplex (q := q)
  have hq0 : 0 < ‖(q : ℂ_[q])‖ := norm_pos_iff.2 dlogDiscDivision_q_ne
  set R : ℝ := ∑ j, ‖x j‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hR) hq
  set n : ℕ := q ^ N with hndef
  have hn : ‖(n : ℂ_[q])‖ = ‖(q : ℂ_[q])‖ ^ N := by simp [n, norm_pow]
  have hxb : ∀ j, ‖(n • x) j‖ ≤ 1 := by
    intro j
    rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, hn]
    have hj : ‖x j‖ ≤ R := by
      have := Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ j)
      linarith
    calc ‖(q : ℂ_[q])‖ ^ N * ‖x j‖ ≤ ‖(q : ℂ_[q])‖ ^ N * R :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right hN.le hR.le
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hyb' : ∀ j, ‖(n • y) j‖ ≤ 1 := by
    intro j
    rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, hn]
    exact mul_le_one₀ (pow_le_one₀ hq0.le hq.le) (norm_nonneg _) (hyb j)
  funext j
  have hz : ∀ m, ‖x j - y j‖ ≤ ‖(q : ℂ_[q])‖ ^ m := by
    intro m
    have hu := H.2.2.2 (n • e) (m + N) _ _ hxb hyb' (levelVector_nsmul H (hx _) n)
      (levelVector_nsmul H (hy _) n) j
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, norm_mul, hn,
      pow_add, mul_comm (‖(q : ℂ_[q])‖ ^ m)] at hu
    exact le_of_mul_le_mul_left hu (pow_pos hq0 N)
  have : ‖x j - y j‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq)
      (Filter.Eventually.of_forall hz)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end K
end PadicSections
