import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.ClosePoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem norm_coeff_le_norm_laurent (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖C.co x j i‖ ≤ ‖x‖ :=
  (C.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem norm_laurentConst_le (t : ℂ_[l]) : ‖C.c t‖ ≤ ‖t‖ := by
  rw [C.nr _ _ (norm_nonneg _)]
  intro j i
  rw [C.cs]
  split_ifs <;> simp

theorem laurentConst_mem_B (t : ℂ_[l]) : C.c t ∈ C.B := by
  rw [(C.ft _).2.1]
  funext p
  simp only [po, C.cs]
  rw [if_neg (by omega)]
  rfl

theorem discEval_centre_eq_constCoeff (x : K) (j : Fin (r + 1)) : C.ev x j 0 = C.co x j 0 := by
  unfold Lr.ev
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

theorem norm_discEval_sub_discEval_zero_lt_one (x : K) (hx : ‖x‖ ≤ 1) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    ‖C.ev x j z - C.ev x j 0‖ < 1 := by
  have hb : ∀ n : ℕ, ‖C.co x j n * z ^ n‖ ≤ ‖z‖ ^ n := fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) ((norm_coeff_le_norm_laurent C x j n).trans hx)
  have hs : Summable fun n : ℕ => C.co x j n * z ^ n :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) hb
  rw [discEval_centre_eq_constCoeff]
  unfold Lr.ev
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, pow_zero, mul_one, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_) hz
  refine (hb (n + 1)).trans ?_
  simpa using pow_le_of_le_one (norm_nonneg z) hz.le (Nat.succ_ne_zero n)

theorem norm_constCoeff_eq_one_of_unit (u : K) (hu : u ∈ C.B) (hn : ‖u‖ ≤ 1) (hU : Un C.B u) (j : Fin (r + 1)) : ‖C.co u j 0‖ = 1 := by
  obtain ⟨v, hv, huv, hvn⟩ := hU
  have neg : ∀ w ∈ C.B, ∀ i : ℤ, i < 0 → C.co w j i = 0 := by
    intro w hw i hi
    have h := congrFun ((C.ft w).2.1.1 hw) (j, (-i - 1).toNat)
    simp only [po] at h
    have : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by omega
    rw [this] at h
    exact h
  have hs := C.mu u v j 0
  rw [huv] at hs
  have h1 : C.co (1 : K) j 0 = 1 := by rw [← map_one C.c, C.cs]; simp
  rw [h1] at hs
  have hs' : HasSum (fun i => C.co u j i * C.co v j (0 - i)) (C.co u j 0 * C.co v j (0 - 0)) := by
    apply hasSum_single 0
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [neg u hu i h, zero_mul]
    · rw [neg v hv (0 - i) (by omega), mul_zero]
  have e := hs.unique hs'
  have ha := (norm_coeff_le_norm_laurent C u j 0).trans hn
  have hb := (norm_coeff_le_norm_laurent C v j (0 - 0)).trans hvn
  have hn1 : ‖C.co u j 0‖ * ‖C.co v j (0 - 0)‖ = 1 := by rw [← norm_mul, ← e, norm_one]
  have h0 : 0 ≤ ‖C.co v j (0 - 0)‖ := norm_nonneg _
  nlinarith [norm_nonneg (C.co u j 0)]

end D
end PadicSections.G.LocalCurveModels
