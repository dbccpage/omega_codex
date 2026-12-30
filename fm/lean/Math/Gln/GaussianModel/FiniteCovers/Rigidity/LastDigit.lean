import Gln.GaussianModel.FiniteCovers.Rigidity.BlindCoherenceContinuity
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.Main

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {Z : Flow} {κ : Z → ℝ} {W : Loads Z ℕ} {r : ℝ} {I e b : ℕ}

theorem IsRegion.confined (h : IsRegion κ) : Confined κ := .of_continuous h.smooth.continuous h.compact

structure IsRun (r : ℝ) (κ : Z → ℝ) (I : ℕ) (W : Loads Z ℕ) (e : ℕ) : Prop where
  subset : W.index ⊆ .range I
  κ_eq (i) : W.κ i = κ
  price : W.price = I ^ 10
  mem : e ∈ W.index
  le : ∀ i ∈ W.index, r ^ i ≤ r ^ e

namespace IsRun
variable (h : IsRun r κ I W e)
include h

theorem card_le : W.index.card ≤ I := by simpa using Finset.card_le_card h.subset
theorem one_le : 1 ≤ I := Nat.one_le_of_lt (Finset.mem_range.1 (h.subset h.mem))
theorem price_one_le_multiplierConstant : 1 ≤ W.price := h.price ▸ one_le_pow₀ (mod_cast h.one_le)
theorem separate (k : IsRegion κ) (two : 2 ≤ b) : Separate W (b ^ ·) κ := ⟨Nat.pow_right_injective two, h.κ_eq, k.confined, k.nonneg, k.integral⟩

theorem exists_order (p : 0 < r) (o : r ≠ 1) : ∃ d : ℕ → ℕ, Set.InjOn d W.index ∧ ∀ i ∈ W.index, r ^ i / r ^ e = min r r⁻¹ ^ d i := by
  rcases o.lt_or_gt with o | o
  · have l i m : e ≤ i := (pow_le_pow_iff_right_of_lt_one₀ p o).1 (h.le i m)
    refine ⟨(· - e), fun i m j k _ => by have := l i m; have := l j k; grind, fun i m => ?_⟩
    rw [min_eq_left (o.le.trans ((one_le_inv₀ p).2 o.le)), pow_sub₀ _ p.ne' (l i m), div_eq_mul_inv]
  · have l i m : i ≤ e := (pow_le_pow_iff_right₀ o).1 (h.le i m)
    refine ⟨(e - ·), fun i m j k _ => by have := l i m; have := l j k; grind, fun i m => ?_⟩
    rw [min_eq_right ((inv_le_one_of_one_le₀ o.le).trans o.le), inv_pow_sub₀ p.ne' (l i m), div_eq_inv_mul]

end IsRun

variable {L : Lin} [World L] {ℓ : ℕ} {R : Digits L ℓ} (c : Leads R)

theorem exists_perturbationRadius (p : 0 < r) (o : r ≠ 1) (A : ℝ) : ∃ K ≥ 0, ∀ ε > 0, ∃ η > 0, ∃ m : ℕ, ∀ (Z : Flow) (κ : Z → ℝ) (I W e), IsRun r κ I W e →
    ∃ s ⊆ W.index, s.card ≤ m ∧ ∀ x : ℕ → ℝ, (∀ i, x i ∈ Set.Icc 0 A) → ∑ i ∈ W.index, perturbationRadius c (r ^ i / r ^ e * x i) ≤ K ∧
      ((∀ i ∈ s, x i ≤ η) → ∑ i ∈ W.index, perturbationRadius c (r ^ i / r ^ e * x i) ≤ ε) := by
  have q : 0 < min r r⁻¹ := by positivity
  have l : min r r⁻¹ < 1 := min_lt_iff.2 (o.lt_or_gt.imp id inv_lt_one_of_one_lt₀)
  have S : Summable fun k => perturbationRadius c (min r r⁻¹ ^ k * |A|) := by
    simp only [perturbationRadius, Real.mul_rpow (pow_nonneg q.le _) (abs_nonneg _), ← Real.rpow_pow_comm q.le]
    exact ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one q.le l (by norm_num))).mul_right _).mul_left _
  let F (m k : ℕ) := perturbationRadius c (min r r⁻¹ ^ k * if k < m then min |A| (1 / (m + 1)) else |A|)
  have n m k : 0 ≤ F m k := wobble_nonneg c (by positivity)
  have u m k : F m k ≤ perturbationRadius c (min r r⁻¹ ^ k * |A|) := by simp only [F]; gcongr; split_ifs <;> simp
  have t := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := F) (g := 0) S (fun k => tendsto_perturbationRadius c (by
    refine .congr' ?_ (by simpa using ((tendsto_const_nhds (x := |A|)).min tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (min r r⁻¹ ^ k))
    filter_upwards [eventually_gt_atTop k] with m h; simp [h])) (.of_forall fun m k => (Real.norm_of_nonneg (n m k)).trans_le (u m k))
  refine ⟨∑' k, F 0 k, tsum_nonneg (n 0), fun ε P => ?_⟩
  obtain ⟨m, k⟩ := (t.eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨1 / (m + 1), by positivity, m, fun Z κ I W e h => ?_⟩
  obtain ⟨d, j, E⟩ := h.exists_order p o
  refine ⟨W.index.filter (d · < m), Finset.filter_subset .., (Finset.card_le_card_of_injOn d (t := .range m) (by simp [Set.MapsTo])
    (j.mono (Finset.coe_subset.2 (Finset.filter_subset ..)))).trans (by simp), fun x a => ?_⟩
  have v (m : ℕ) (s : ∀ i ∈ W.index.filter (d · < m), x i ≤ 1 / (m + 1)) : ∑ i ∈ W.index, perturbationRadius c (r ^ i / r ^ e * x i) ≤ ∑' k, F m k := by
    refine le_trans ?_ ((S.of_nonneg_of_le (n m) (u m)).sum_le_tsum (W.index.image d) fun k _ => n m k)
    rw [Finset.sum_image j]; refine Finset.sum_le_sum fun i w => ?_
    have := (a i).1; have b := (a i).2.trans (le_abs_self A)
    simp only [E i w, F]; gcongr; split_ifs with k; exacts [le_min b (s i (by simp [w, k])), b]
  exact ⟨v 0 (by simp), fun s => (v m s).trans k⟩

variable [Fact ℓ.Prime] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} [SlidingFunctions.Values T] {M : Frame Z}

theorem Frame.coh_empty {N μ} [NeZero N] (h : W.index = ∅) : M.coh W T c μ N 0 ≤ 0 := le_of_tendsto' (M.tendsto_coh W T c μ .zero) fun n =>
  le_of_tendsto' (tendsto_remoteBandCoherence W T (M.constantMarks c μ .zero)) fun z => (pow_le_pow_left₀ (Flag.norm_nonneg _)
    (norm_le_burden W T (M.bddFlags_marks c μ .zero) (M.norm_marks_le c μ) 0 z) 2).trans (by simp [Frobenius.burden, h])

theorem Frame.Integral.exists_increment [LieValues T] (h : M.Integral T) (two : 2 ≤ b) (r : ℝ) : ∃ c₀ > 0, ∀ᶠ N in atTop, ∀ κ, IsRegion κ →
    ∀ᶠ I in atTop, ∃ W e, IsRun r κ I W e ∧ M.coh (only W (b ^ · ≠ b ^ e)) T c (b ^ ·) N 0 + c₀ ≤ M.coh W T c (b ^ ·) N 0 := by
  obtain ⟨a, p, l⟩ := h.le_coh_run c two
  refine ⟨a / 2, half_pos p, ?_⟩
  filter_upwards [l, eventually_ne_atTop 0] with N l n κ k
  have : NeZero N := ⟨n⟩
  obtain ⟨B, u⟩ := k.confined.bounded
  filter_upwards [l κ k 10, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max B 1)] with I l i
  rw [max_le_iff] at i
  let V (s) (m : s ⊆ Finset.range I) : Loads Z ℕ := ⟨s, fun _ => κ, I ^ 10, fun _ => k.confined, fun _ => k.nonneg, pow_pos (by linarith) _, fun ζ => by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul (b := (I : ℝ)) (by simpa using Finset.card_le_card m) ((le_of_abs_le (u ζ)).trans i.1) (k.nonneg ζ) (by simp)).trans
      ((sq _).ge.trans (pow_le_pow_right₀ i.2 (by simp)))⟩
  by_contra! f
  have v s : ∀ m, M.coh (V s m) T c (b ^ ·) N 0 ≤ a / 2 * s.card := by
    induction s using Finset.induction_on_max_value (r ^ ·) with
    | empty => exact fun m => by simpa using Frame.coh_empty c (W := V ∅ m) rfl
    | insert e s n k ih =>
      intro m
      have w := f (V _ m) e ⟨m, fun _ => rfl, rfl, by simp [V], by simpa [V]⟩
      have j := (Finset.subset_insert e s).trans m
      rw [show only (V _ m) (b ^ · ≠ b ^ e) = V s j by simp only [only, V, (Nat.pow_right_injective two).ne_iff]; congr 1; grind] at w
      rw [Finset.card_insert_of_notMem n]; push_cast; linarith [ih j]
  have w := (l (V _ le_rfl) rfl (fun _ => rfl) ⟨one_le_pow₀ i.2, le_rfl⟩).trans (v _ le_rfl)
  rw [Finset.card_range] at w; nlinarith

end FiniteCoverTheory.Rigid
