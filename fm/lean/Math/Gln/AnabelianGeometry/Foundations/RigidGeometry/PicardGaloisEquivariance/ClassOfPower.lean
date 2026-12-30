import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DensityStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Sh
variable {K : Type} [NormedCommRing K]

theorem splitting_norm_natCast_le_one (C : Ce K) (q : ℕ) : ‖(q : K)‖ ≤ 1 := by
  have := C.um.1
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih C.um.2.2.1)

theorem norm_one_add_pow_prime_sub_one_le₂ (C : Ce K) (l : ℕ) (hl : l.Prime) (s : ℝ) (hs1 : s ≤ 1) (w : K) (hw : ‖w‖ ≤ s) :
    ‖(1 + w) ^ l - 1‖ ≤ max ‖(l : K)‖ (s ^ (l - 1)) * ‖w‖ := by
  have := C.um.1
  have hw1 : ‖w‖ ≤ 1 := hw.trans hs1
  have e : (1 + w) ^ l - 1 = ∑ i ∈ Finset.range l, w ^ (i + 1) * (Nat.choose l (i + 1) : K) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)) fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hwp : ‖w ^ (i + 1)‖ ≤ ‖w‖ ^ (i + 1) := norm_pow_le' _ (Nat.succ_pos i)
  refine (norm_mul_le _ _).trans ?_
  by_cases hil : i + 1 = l
  · rw [hil, Nat.choose_self, Nat.cast_one]
    rw [hil] at hwp
    have e2 : ‖w‖ ^ l = ‖w‖ ^ (l - 1) * ‖w‖ := by
      rw [← pow_succ]; congr 1; have := hl.one_lt; omega
    calc ‖w ^ l‖ * ‖(1 : K)‖ ≤ ‖w‖ ^ l * 1 := mul_le_mul hwp C.um.2.2.1 (norm_nonneg _) (by positivity)
      _ = ‖w‖ ^ (l - 1) * ‖w‖ := by rw [mul_one, e2]
      _ ≤ s ^ (l - 1) * ‖w‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
      _ ≤ max ‖(l : K)‖ (s ^ (l - 1)) * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · obtain ⟨q, hq⟩ := hl.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    rw [hq, Nat.cast_mul]
    calc ‖w ^ (i + 1)‖ * ‖(l : K) * (q : K)‖ ≤ ‖w‖ * (‖(l : K)‖ * 1) :=
          mul_le_mul (hwp.trans (pow_le_of_le_one (norm_nonneg _) hw1 (Nat.succ_ne_zero i)))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (splitting_norm_natCast_le_one C q) (norm_nonneg _)))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖(l : K)‖ * ‖w‖ := by ring
      _ ≤ max ‖(l : K)‖ (s ^ (l - 1)) * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

theorem norm_pow_prime_pow_sub_one_le₅ (C : Ce K) (l : ℕ) (hl : l.Prime) (s : ℝ) (hs1 : s ≤ 1)
    (hc : max ‖(l : K)‖ (s ^ (l - 1)) ≤ 1) (u : K) (hu : ‖u - 1‖ ≤ s) (m : ℕ) :
    ‖u ^ (l ^ m) - 1‖ ≤ (max ‖(l : K)‖ (s ^ (l - 1))) ^ m * ‖u - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : ‖u ^ (l ^ m) - 1‖ ≤ s :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ((norm_nonneg _).trans (le_max_left _ _)) hc)).trans hu)
    have h2 := norm_one_add_pow_prime_sub_one_le₂ C l hl s hs1 (u ^ (l ^ m) - 1) hb
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at h2
    refine h2.trans ?_
    rw [pow_succ, mul_comm _ (max _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih ((norm_nonneg _).trans (le_max_left _ _))

theorem cl_pow_eq_nsmul_cl (C : Ce K) (u : K) (hu : IsUnit u) (n : ℕ) : C.cl (u ^ n) = n • C.cl u := by
  unfold Ce.cl
  rw [dif_pos (hu.pow n), dif_pos hu]
  have h : (hu.pow n).unit = hu.unit ^ n := Units.ext (by simp)
  rw [h, ofMul_pow]
  exact QuotientAddGroup.mk_nsmul _ _ _
end Sh
end PadicSections.G.LocalCurveModels
