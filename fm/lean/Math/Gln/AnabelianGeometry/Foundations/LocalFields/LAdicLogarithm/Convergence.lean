import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.UltrametricEstimates

noncomputable section

namespace PadicSections
namespace G
namespace PadicLogLimitConvergence

open Filter Topology

variable (l : ℕ) [Fact l.Prime]

theorem padicAlgCl_norm_prime₃ : ‖(l : PadicAlgCl l)‖ = (l : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := l) (l : ℚ_[l])
  rw [map_natCast, Padic.norm_p] at h
  exact h

theorem padicAlgCl_norm_prime_pos₃ : 0 < ‖(l : PadicAlgCl l)‖ := by
  rw [padicAlgCl_norm_prime₃]; have := (Fact.out : l.Prime).pos; positivity

theorem padicAlgCl_norm_prime_lt_one₅ : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [padicAlgCl_norm_prime₃]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem padicAlgCl_natCast_prime_ne_zero : (l : PadicAlgCl l) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero

theorem reg_pow (z : PadicAlgCl l) (hz : ‖z - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2) (n : ℕ) :
    ‖z ^ (l ^ n) - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖ := by
  have e0 := (padicAlgCl_norm_prime_pos₃ l).le
  have e1 := (padicAlgCl_norm_prime_lt_one₅ l).le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have hu : ‖z ^ l ^ n - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ e0 e1)).trans hz)
    have hu' : ‖z ^ l ^ n - 1‖ ≤ ‖(l : PadicAlgCl l)‖ :=
      hu.trans (pow_le_of_le_one e0 e1 two_ne_zero)
    have hu1 : ‖z ^ l ^ n - 1‖ ≤ 1 := hu'.trans e1
    refine (PadicLogLimitEstimates.step_norm _ l hu1).trans ?_
    have hb : max (‖(l : PadicAlgCl l)‖ * ‖z ^ l ^ n - 1‖) (‖z ^ l ^ n - 1‖ ^ 2)
        ≤ ‖(l : PadicAlgCl l)‖ * ‖z ^ l ^ n - 1‖ := by
      refine max_le le_rfl ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
    refine hb.trans ?_
    calc ‖(l : PadicAlgCl l)‖ * ‖z ^ l ^ n - 1‖
        ≤ ‖(l : PadicAlgCl l)‖ * (‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖) :=
          mul_le_mul_of_nonneg_left ih e0
      _ = _ := by ring

theorem reg_diff (z : PadicAlgCl l) (hz : ‖z - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2) (n : ℕ) :
    ‖PadicLogLimitEstimates.sq l z (n + 1) - PadicLogLimitEstimates.sq l z n‖ ≤ ‖(l : PadicAlgCl l)‖ ^ (n + 1) * ‖z - 1‖ := by
  have e0 := (padicAlgCl_norm_prime_pos₃ l).le
  have e1 := (padicAlgCl_norm_prime_lt_one₅ l).le
  have hl := padicAlgCl_natCast_prime_ne_zero l
  have hp := reg_pow l z hz n
  have hu : ‖z ^ l ^ n - 1‖ ≤ 1 :=
    hp.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ e0 e1)).trans
      (hz.trans (pow_le_one₀ e0 e1)))
  have e : PadicLogLimitEstimates.sq l z (n + 1) - PadicLogLimitEstimates.sq l z n
      = ((z ^ l ^ n) ^ l - 1 - (l : PadicAlgCl l) * (z ^ l ^ n - 1)) / (l : PadicAlgCl l) ^ (n + 1) := by
    have h1 : (l : PadicAlgCl l) ^ n ≠ 0 := pow_ne_zero _ hl
    simp only [PadicLogLimitEstimates.sq]
    rw [pow_succ l n, pow_mul]
    field_simp
    ring
  rw [e, norm_div, norm_pow, div_le_iff₀ (pow_pos (padicAlgCl_norm_prime_pos₃ l) _)]
  calc ‖(z ^ l ^ n) ^ l - 1 - (l : PadicAlgCl l) * (z ^ l ^ n - 1)‖
      ≤ ‖z ^ l ^ n - 1‖ ^ 2 := PadicLogLimitEstimates.step _ l hu
    _ ≤ (‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = (‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖) * (‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖) := pow_two _
    _ ≤ (‖(l : PadicAlgCl l)‖ ^ n * ‖z - 1‖) * (‖(l : PadicAlgCl l)‖ ^ n * ‖(l : PadicAlgCl l)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (pow_nonneg e0 _)) (by positivity)
    _ = _ := by ring

theorem reg_near (z : PadicAlgCl l) (hz : ‖z - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2) (n : ℕ) :
    ‖PadicLogLimitEstimates.sq l z n - (z - 1)‖ ≤ ‖(l : PadicAlgCl l)‖ * ‖z - 1‖ := by
  have e0 := (padicAlgCl_norm_prime_pos₃ l).le
  have e1 := (padicAlgCl_norm_prime_lt_one₅ l).le
  induction n with
  | zero => rw [PadicLogLimitEstimates.sq_zero, sub_self, norm_zero]; positivity
  | succ n ih =>
    have e : PadicLogLimitEstimates.sq l z (n + 1) - (z - 1)
        = (PadicLogLimitEstimates.sq l z (n + 1) - PadicLogLimitEstimates.sq l z n) + (PadicLogLimitEstimates.sq l z n - (z - 1)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    exact (reg_diff l z hz n).trans
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one e0 e1 (Nat.succ_ne_zero n)) (norm_nonneg _))

theorem reg_conv (z : PadicAlgCl l) (hz : ‖z - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2) :
    ∃ L, Tendsto (PadicLogLimitEstimates.sq l z) atTop (𝓝 L) := by
  have hcau : CauchySeq (PadicLogLimitEstimates.sq l z) := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric (C := ‖(l : PadicAlgCl l)‖ * ‖z - 1‖)
      (padicAlgCl_norm_prime_lt_one₅ l) (fun n => ?_)
    rw [norm_sub_rev]
    calc _ ≤ ‖(l : PadicAlgCl l)‖ ^ (n + 1) * ‖z - 1‖ := reg_diff l z hz n
      _ = _ := by ring
  let K := IntermediateField.adjoin ℚ_[l] ({z} : Set (PadicAlgCl l))
  have hfd : FiniteDimensional ℚ_[l] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hcomp : IsComplete ((Subalgebra.toSubmodule K.toSubalgebra : Submodule ℚ_[l] (PadicAlgCl l)) :
      Set (PadicAlgCl l)) := by
    have : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule K.toSubalgebra) := hfd
    exact Submodule.complete_of_finiteDimensional _
  have hzK : z ∈ K := IntermediateField.mem_adjoin_simple_self ℚ_[l] z
  have mem : ∀ n, PadicLogLimitEstimates.sq l z n ∈
      ((Subalgebra.toSubmodule K.toSubalgebra : Submodule ℚ_[l] (PadicAlgCl l)) : Set (PadicAlgCl l)) := by
    intro n
    show PadicLogLimitEstimates.sq l z n ∈ K
    exact div_mem (sub_mem (pow_mem hzK _) (one_mem _)) (pow_mem (natCast_mem _ _) _)
  obtain ⟨L, -, hL⟩ := cauchySeq_tendsto_of_isComplete hcomp mem hcau
  exact ⟨L, hL⟩

end PadicLogLimitConvergence
end G
end PadicSections
