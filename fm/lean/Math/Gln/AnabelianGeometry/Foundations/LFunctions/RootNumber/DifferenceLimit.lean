import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.DegreeDescent
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem diff_lim (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) (hχ : ∀ z, ‖(χ z : PadicAlgCl l)‖ = 1) {e : ℕ} (he : 0 < e)
    (Y : HE.GK K → PadicAlgCl l)
    (happ : ∀ k : ℕ, ∃ h : HE.GK K → PadicAlgCl l, (∀ t, ‖Y t - h t‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k) ∧
      Tendsto (fun n : ℕ => tS pi S h χ (e * l ^ n) / (l : PadicAlgCl l) ^ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => tS pi S (fun t => h (t ^ l)) (χ ^ l) (e * l ^ n) /
        (l : PadicAlgCl l) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (tS pi S Y χ (e * l ^ (n + 1)) -
      tS pi S (fun t => Y (t ^ l)) (χ ^ l) (e * l ^ n)) / (l : PadicAlgCl l) ^ (n + 1)) atTop
      (𝓝 0) := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hlO : (l : PadicAlgCl l) ≠ 0 := by exact_mod_cast hl0.ne'
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hl1
  obtain ⟨h, hap, h1, h2⟩ := happ k
  have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
  have h3 : Tendsto (fun n : ℕ => (tS pi S h χ (e * l ^ (n + 1)) -
      tS pi S (fun t => h (t ^ l)) (χ ^ l) (e * l ^ n)) / (l : PadicAlgCl l) ^ (n + 1)) atTop
      (𝓝 0) := by
    have := h1'.sub (h2.div_const (l : PadicAlgCl l))
    rw [zero_div, sub_zero] at this
    refine this.congr fun n => ?_
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h3 ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hA := hN n hn
  rw [dist_zero_right] at hA ⊢
  have hm1 : 0 < e * l ^ (n + 1) := Nat.mul_pos he (pow_pos hl0 _)
  have hm0 : 0 < e * l ^ n := Nat.mul_pos he (pow_pos hl0 _)
  have hst := norm_tS_sub_tS_pow_pred_le hF pi S (fun t => Y t - h t) χ hχ (pow_nonneg (norm_nonneg _) k) hap
    he (Nat.le_add_left 1 n)
  simp only [Nat.add_sub_cancel] at hst
  rw [tS_sub_fun hF pi S _ _ χ hm1, tS_sub_fun hF pi S (fun t => Y (t ^ l)) (fun t => h (t ^ l)) _ hm0] at hst
  have hsplit : (tS pi S Y χ (e * l ^ (n + 1)) - tS pi S (fun t => Y (t ^ l)) (χ ^ l) (e * l ^ n)) /
      (l : PadicAlgCl l) ^ (n + 1) =
      (tS pi S h χ (e * l ^ (n + 1)) - tS pi S (fun t => h (t ^ l)) (χ ^ l) (e * l ^ n)) /
        (l : PadicAlgCl l) ^ (n + 1) +
      (tS pi S Y χ (e * l ^ (n + 1)) - tS pi S h χ (e * l ^ (n + 1)) -
        (tS pi S (fun t => Y (t ^ l)) (χ ^ l) (e * l ^ n) -
          tS pi S (fun t => h (t ^ l)) (χ ^ l) (e * l ^ n))) / (l : PadicAlgCl l) ^ (n + 1) := by
    field_simp
    ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hA ?_)
  have hpos : 0 < ‖(l : PadicAlgCl l)‖ ^ (n + 1) := pow_pos (norm_pos_iff.2 hlO) _
  rw [norm_div, norm_pow, div_lt_iff₀ hpos]
  calc _ ≤ ‖(l : PadicAlgCl l)‖ ^ (n + 1) * ‖(l : PadicAlgCl l)‖ ^ k := hst
    _ < ε * ‖(l : PadicAlgCl l)‖ ^ (n + 1) := by rw [mul_comm]; exact mul_lt_mul_of_pos_right hk hpos

end FunctionFieldLFunctionRoots
end G
end PadicSections
