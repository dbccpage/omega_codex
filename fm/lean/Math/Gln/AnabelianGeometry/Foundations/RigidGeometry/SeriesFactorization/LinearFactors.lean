import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K2
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem summable_shifted_tail_mul_pow (f : ℕ → S) (hf : ∀ n, ‖f n‖ ≤ 1) {z : S} (hz : ‖z‖ < 1) (n : ℕ) :
    Summable fun k : ℕ => f (n + 1 + k) * z ^ k := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) fun k => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hf _)

theorem norm_tsum_le_of_forall_le_ultrametric {g : ℕ → S} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, ‖g k‖ ≤ δ) : ‖∑' k, g k‖ ≤ δ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hδ h

def LinearQuotientCoeff (f : ℕ → S) (z : S) (n : ℕ) : S := ∑' k : ℕ, f (n + 1 + k) * z ^ k

theorem linearQuotientCoeff_eq_add_mul_succ (f : ℕ → S) (hf : ∀ n, ‖f n‖ ≤ 1) {z : S} (hz : ‖z‖ < 1) (n : ℕ) :
    LinearQuotientCoeff f z n = f (n + 1) + z * LinearQuotientCoeff f z (n + 1) := by
  unfold LinearQuotientCoeff
  rw [(summable_shifted_tail_mul_pow f hf hz n).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun k => ?_
    rw [pow_succ]; ring_nf

theorem mk_eq_X_sub_C_mul_linearQuotient (f : ℕ → S) (hf : ∀ n, ‖f n‖ ≤ 1) {z : S} (hz : ‖z‖ < 1) (h0 : HasSum (fun n => f n * z ^ n) 0) :
    PowerSeries.mk f = (PowerSeries.X - PowerSeries.C z) * PowerSeries.mk (LinearQuotientCoeff f z) := by
  ext n
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, zero_sub]
    have hs : Summable fun n => f n * z ^ n := h0.summable
    have e1 := hs.tsum_eq_zero_add
    rw [h0.tsum_eq] at e1
    have e2 : z * LinearQuotientCoeff f z 0 = ∑' k : ℕ, f (k + 1) * z ^ (k + 1) := by
      unfold LinearQuotientCoeff; rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ]; ring_nf
    rw [e2]; simp only [pow_zero, mul_one] at e1
    linear_combination -e1
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, linearQuotientCoeff_eq_add_mul_succ f hf hz n]; ring
end K2

section K2b
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem exists_linear_factors_of_bounded_series (hWr : SeriesHasRootInOpenDisc) [IsAlgClosed S] : ∀ (e : ℕ) (f : ℕ → S), (∀ n, ‖f n‖ ≤ 1) → ‖f e‖ = 1 →
    (∀ n < e, ‖f n‖ < 1) → ∃ m : Multiset S, Multiset.card m = e ∧ (∀ z ∈ m, ‖z‖ < 1) ∧ ∃ g : ℕ → S, (∀ n, ‖g n‖ ≤ 1) ∧
      PowerSeries.mk f = (m.map fun z => PowerSeries.X - PowerSeries.C z).prod * PowerSeries.mk g := by
  intro e
  induction e with
  | zero => intro f hf _ _; exact ⟨0, rfl, by simp, f, hf, by simp⟩
  | succ e ih =>
    intro f hf he hlt
    obtain ⟨z, hz, h0⟩ := hWr S inferInstance inferInstance inferInstance f (e + 1) (Nat.succ_pos e) hf he hlt
    have hq1 : ∀ n, ‖LinearQuotientCoeff f z n‖ ≤ 1 := fun n => norm_tsum_le_of_forall_le_ultrametric zero_le_one fun k => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hf _) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hz.le)
    have hzq : ∀ n, ‖z * LinearQuotientCoeff f z n‖ < 1 := fun n => by
      rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hq1 _)) hz
    have hqe : ‖LinearQuotientCoeff f z e‖ = 1 := by
      rw [linearQuotientCoeff_eq_add_mul_succ f hf hz, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [he]; exact (hzq _).ne'), he]
      exact max_eq_left (hzq _).le
    have hqlt : ∀ n < e, ‖LinearQuotientCoeff f z n‖ < 1 := fun n hn => by
      rw [linearQuotientCoeff_eq_add_mul_succ f hf hz]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hlt _ (by omega)) (hzq _))
    obtain ⟨m, hm, hmz, g, hg, hfg⟩ := ih (LinearQuotientCoeff f z) hq1 hqe hqlt
    refine ⟨z ::ₘ m, by simp [hm], fun w hw => ?_, g, hg, ?_⟩
    · rcases Multiset.mem_cons.1 hw with rfl | hw
      exacts [hz, hmz w hw]
    · rw [mk_eq_X_sub_C_mul_linearQuotient f hf hz h0, hfg, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
end K2b
end PadicSections.G.LocalCurveModels
