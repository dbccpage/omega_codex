import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.PositiveDefiniteBump
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Grand.Label
open MeasureTheory Filter Topology Set Entry Schwartz
open scoped SchwartzMap ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_schwartz_hasSum {ι : Type} {f : ι → 𝓢(E, ℝ)} (h : ∀ k, Summable fun i => size k (f i)) :
    ∃ F : 𝓢(E, ℝ), ∀ u, HasSum (fun i => f i u) (F u) := by
  have le (k j i) (u : E) : ‖u‖ ^ k * ‖iteratedFDeriv ℝ j (f i) u‖ ≤ size (k + j) (f i) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (size_le_iff.1 le_rfl j (by omega) u)
    exact (pow_le_pow_left₀ (norm_nonneg _) (by simp) k).trans (pow_le_pow_right₀ (by simp) (by omega))
  have le₀ (j i) (u : E) : ‖iteratedFDeriv ℝ j (f i) u‖ ≤ size j (f i) := by simpa using le 0 j i u
  refine ⟨⟨fun u => ∑' i, f i u, contDiff_tsum (N := ⊤) (fun i => (f i).smooth ⊤) (fun k _ => h k) fun j i u _ => le₀ j i u,
    fun k j => ⟨∑' i, size (k + j) (f i), fun u => ?_⟩⟩, fun u => ((h 0).of_norm_bounded fun i => by simpa using le₀ 0 i u).hasSum⟩
  have s := (h j).of_nonneg_of_le (fun _ => norm_nonneg _) (le₀ j · u)
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (fun i => (f i).smooth ⊤) (fun k _ => h k) (fun j i u _ => le₀ j i u) le_top]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm s) (by positivity)).trans ?_
  rw [← tsum_mul_left]
  exact (s.mul_left _).tsum_le_tsum (le k j · u) (h _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_majorant {ι : Type} (r : ι → E) (f : ι → ℝ) (h : ∀ k : ℕ, ∃ C, ∀ i, (1 + ‖r i‖) ^ k * f i ≤ C) :
    ∃ M : 𝓢(E, ℝ), (∀ u, 0 ≤ M u) ∧ (∀ u, M (-u) = M u) ∧ (∀ ξ, 0 ≤ cosine M ξ) ∧ ∀ i, f i ≤ M (r i) := by
  choose C hC using h
  obtain ⟨ε, hε, half⟩ := Metric.eventually_nhds_iff.1 <|
    (continuousAt_const (y := (2⁻¹ : ℝ))).eventually_lt (Entry.round E 1).continuous.continuousAt (x₀ := 0)
      (by rw [(isBump_round one_pos).zero]; norm_num)
  let a (m : ℕ) : ℝ := ⨅ k : ℕ, |C k| / (1 + m : ℝ) ^ k
  have a₀ (m) : 0 ≤ a m := le_ciInf fun k => by positivity
  have a₁ (m k) : a m ≤ |C k| / (1 + m : ℝ) ^ k := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ k
  have w (m : ℕ) : 0 < (1 + m : ℝ) / ε := by positivity
  have b (m : ℕ) := isBump_round (E := E) (w m)
  have nn (k) (g : 𝓢(E, ℝ)) : 0 ≤ size k g := le_trans (by positivity) (size_le_iff.1 le_rfl 0 k.zero_le 0)
  obtain ⟨M, hM⟩ := exists_schwartz_hasSum (f := fun m : ℕ => (2 * a m) • Entry.round E ((1 + m : ℝ) / ε)) fun k => by
    have s : Summable fun m : ℕ => ((1 + m : ℝ) ^ 2)⁻¹ := by
      simpa [add_comm] using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine (s.mul_left (2 * |C (k + 2)| * ((1 + ε⁻¹) * (1 + ε)) ^ k * size k (Entry.round E 1))).of_nonneg_of_le (fun _ => nn _ _) fun m => ?_
    have m₁ : (1 : ℝ) ≤ 1 + m := by simp
    have h₁ := size_stretch_le (w m) (f := Entry.round E 1) (g := Entry.round E ((1 + m : ℝ) / ε)) (a := 0)
      (fun u => by rw [round_apply (w m).ne', sub_zero]) k
    have h₂ : (1 + ‖(0 : E)‖ + (1 + m : ℝ) / ε) * (1 + ((1 + m : ℝ) / ε)⁻¹) ≤ (1 + m) * ((1 + ε⁻¹) * (1 + ε)) := by
      rw [← mul_assoc, inv_div, norm_zero, mul_one_add (1 + m : ℝ), ← div_eq_mul_inv, add_zero]
      gcongr; exact div_le_self hε.le m₁
    have := nn k (Entry.round E 1)
    replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ k) this)
    refine size_le_iff.2 fun j hj u => ?_
    have h₃ := size_le_iff.1 h₁ j hj u
    change _ * ‖iteratedFDeriv ℝ j ((2 * a m) • ⇑(Entry.round E _)) u‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((Entry.round E _).smooth j).contDiffAt, norm_smul, Real.norm_of_nonneg (by linarith [a₀ m]), mul_left_comm]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (a₁ m (k + 2)) zero_le_two) h₃ (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow, pow_add]; field_simp
  simp only [smul_apply, smul_eq_mul] at hM
  have p (m u) : 0 ≤ 2 * a m * Entry.round E ((1 + m : ℝ) / ε) u := mul_nonneg (by linarith [a₀ m]) ((b m).nonneg u)
  refine ⟨M, fun u => (hM u).nonneg (p · u), fun u => (hM (-u)).unique (by simpa only [(b _).even] using hM u), fun ξ => ?_, fun i => ?_⟩
  · refine (hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (m : ℕ) u => Real.cos (ξ u) * (2 * a m * Entry.round E ((1 + m : ℝ) / ε) u))
      (fun m u => 2 * a m * Entry.round E ((1 + m : ℝ) / ε) u) (fun m => by fun_prop) (fun m => .of_forall fun u => ?_) (.of_forall fun u => (hM u).summable)
      (by simpa only [(hM _).tsum_eq] using M.integrable) (.of_forall fun u => (hM u).mul_left _)).nonneg fun m => ?_
    · rw [norm_mul, Real.norm_of_nonneg (p m u)]; exact mul_le_of_le_one_left (p m u) (Real.abs_cos_le_one _)
    · exact (mul_nonneg (by linarith [a₀ m]) ((b m).definite ξ)).trans_eq (cosine_mul ξ _).symm
  · refine le_trans ?_ (le_hasSum (hM (r i)) ⌊‖r i‖⌋₊ fun m _ => p m _)
    have h₁ : f i ≤ a ⌊‖r i‖⌋₊ := le_ciInf fun k => ((le_div_iff₀' (by positivity)).2 ((hC k i).trans (le_abs_self _))).trans <| by
      gcongr; exact Nat.floor_le (norm_nonneg _)
    have h₂ : 2⁻¹ < Entry.round E ((1 + ⌊‖r i‖⌋₊ : ℝ) / ε) (r i) := by
      rw [round_apply (w _).ne']
      refine half ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (w _), div_mul_cancel₀ _ hε.ne', add_comm]
      exact Nat.lt_floor_add_one _
    nlinarith [a₀ ⌊‖r i‖⌋₊]

end Grand.Label
