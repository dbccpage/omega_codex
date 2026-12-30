import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence

noncomputable section

namespace PadicSections
namespace G
namespace PadicLogLimitExists

open Filter Topology

theorem conv_general (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) (hx : ‖x - 1‖ < 1) :
    ∃ L, Tendsto (PadicLogLimitEstimates.sq l x) atTop (𝓝 L) := by
  have e0 := (PadicLogLimitConvergence.padicAlgCl_norm_prime_pos₃ l).le
  set q := max ‖(l : PadicAlgCl l)‖ ‖x - 1‖ with hqdef
  have hq : q < 1 := max_lt (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l) hx
  have q0 : 0 ≤ q := le_max_of_le_left e0
  have hpow : ∀ n : ℕ, ‖x ^ (l ^ n) - 1‖ ≤ q ^ n * ‖x - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul]
      have hur : ‖x ^ l ^ n - 1‖ ≤ ‖x - 1‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ q0 hq.le))
      have hu1 : ‖x ^ l ^ n - 1‖ ≤ 1 := hur.trans hx.le
      refine (PadicLogLimitEstimates.step_norm _ l hu1).trans ?_
      have hb : max (‖(l : PadicAlgCl l)‖ * ‖x ^ l ^ n - 1‖) (‖x ^ l ^ n - 1‖ ^ 2)
          ≤ q * ‖x ^ l ^ n - 1‖ := by
        refine max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hur.trans (le_max_right _ _)) (norm_nonneg _)
      refine hb.trans ?_
      calc q * ‖x ^ l ^ n - 1‖ ≤ q * (q ^ n * ‖x - 1‖) := mul_le_mul_of_nonneg_left ih q0
        _ = _ := by ring
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos (PadicLogLimitConvergence.padicAlgCl_norm_prime_pos₃ l) 2) hq
  have hz : ‖x ^ (l ^ N) - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 :=
    (hpow N).trans ((mul_le_of_le_one_right (pow_nonneg q0 N) hx.le).trans hN.le)
  obtain ⟨L, hL⟩ := PadicLogLimitConvergence.reg_conv l (x ^ (l ^ N)) hz
  refine ⟨L / (l : PadicAlgCl l) ^ N, (tendsto_add_atTop_iff_nat N).1 ?_⟩
  refine (hL.div_const ((l : PadicAlgCl l) ^ N)).congr' (Eventually.of_forall fun m => ?_)
  exact (PadicLogLimitEstimates.sq_shift l x N m).symm

end PadicLogLimitExists

namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem padicLogLimitConverges_holds : PadicLogLimitConverges := by
  intro l _ x hx
  exact PadicLogLimitExists.conv_general l x hx

theorem padicLogLimitAdditive_holds : PadicLogLimitAdditive := by
  intro l _ x y L M _ _ hx hy
  exact PadicLogLimitEstimates.sq_add_tendsto l (PadicLogLimitConvergence.padicAlgCl_natCast_prime_ne_zero l) (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l) x y L M hx hy

theorem padicLogLimitRootOfUnity_holds : PadicLogLimitRootOfUnity := by
  intro l _ x k hk hxk hx
  obtain ⟨L, hL⟩ := PadicLogLimitExists.conv_general l x hx
  have h1 : PadicLogLimitEstimates.sq l (1 : PadicAlgCl l) = fun _ => 0 := by
    funext n; simp [PadicLogLimitEstimates.sq]
  have hm : ∀ m : ℕ, Tendsto (PadicLogLimitEstimates.sq l (x ^ m)) atTop (𝓝 ((m : PadicAlgCl l) * L)) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, h1]
      exact tendsto_const_nhds
    | succ m ih =>
      rw [pow_succ]
      have := PadicLogLimitEstimates.sq_add_tendsto l (PadicLogLimitConvergence.padicAlgCl_natCast_prime_ne_zero l) (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l) _ _ _ _ ih hL
      convert this using 2
      push_cast
      ring
  have hk1 := hm k
  rw [hxk, h1] at hk1
  have hkL : (k : PadicAlgCl l) * L = 0 := tendsto_nhds_unique hk1 tendsto_const_nhds
  have hk0 : (k : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL0 : L = 0 := (mul_eq_zero.1 hkL).resolve_left hk0
  rw [← hL0]
  exact hL

theorem padicLogLimitInjective_holds : PadicLogLimitInjective := by
  intro l _ x hx h0
  have hn := PadicLogLimitConvergence.reg_near l x hx
  have ht : Tendsto (fun n => ‖PadicLogLimitEstimates.sq l x n - (x - 1)‖) atTop (𝓝 ‖0 - (x - 1)‖) :=
    (h0.sub_const (x - 1)).norm
  have hle : ‖0 - (x - 1)‖ ≤ ‖(l : PadicAlgCl l)‖ * ‖x - 1‖ := le_of_tendsto' ht hn
  rw [zero_sub, norm_neg] at hle
  by_contra hne
  have hpos : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := mul_lt_of_lt_one_left hpos (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l)
  linarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
