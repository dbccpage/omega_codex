import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand.Limit Set
variable {P : Type} [Divisors P] {s : ℝ}

def share (k : ℕ) (s : ℝ) : ℝ := min s (2⁻¹ ^ k) - min s (2⁻¹ ^ (k + 1))

theorem share_mem (k s) : share k s ∈ Icc 0 (2⁻¹ ^ k) := by
  have : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  rw [share, pow_succ]; generalize (2⁻¹ : ℝ) ^ k = x at *; grind

theorem share_mono (k) : Monotone (share k) := fun s t l => by
  have : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  rw [share, share, pow_succ]; generalize (2⁻¹ : ℝ) ^ k = x at *; grind

theorem hasSum_share (m : s ∈ Icc 0 1) : HasSum (share · s) s := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => (share_mem k s).1]
  simp only [share, Finset.sum_range_sub']
  simpa [m.1, m.2] using ((tendsto_const_nhds (x := s)).min (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp) (by norm_num))).const_sub s

theorem hasSum_loss : HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k * (k + 1)) 4 := by
  convert hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (2⁻¹ : ℝ)) (by norm_num) using 1
  · ext; simp [mul_comm]
  · norm_num

theorem exists_convex_of_levels {H b ω E : P → ℝ} {B : ℕ → ℝ → P → ℝ} {M : ℝ} (hH : IsConvex H) (conv : ∀ k s, IsConvex fun p => B k s p + H p)
    (pos : ∀ k s p, 0 ≤ B k s p) (anti : ∀ k p, Antitone (B k · p)) (hb : ∀ p, 0 ≤ b p) (hE : ∀ p, 0 ≤ E p) (size : ∀ p, b p + E p ≤ M * majorant p)
    (hω : ∀ p, ω p ∈ Icc 0 1) (le : ∀ k s p, B k s p ≤ b p + (k + 1) * E p) (far : ∀ k s p, ω p + 2⁻¹ ^ (k + 1) < s → B k s p ≤ (k + 1) * E p)
    (near : ∀ k p, 0 < ω p → b p ≤ B k (ω p) p + (k + 1) * E p) : ∃ V, IsConvex V ∧ ∀ p, |ω p * b p + H p - V p| ≤ 4 * E p := by
  have big (k : ℕ) (s : ℝ) (p : P) : B k s p ≤ (k + 1) * (M * majorant p) := by grw [le, ← size]; nlinarith [hb p, k.cast_nonneg (α := ℝ)]
  have o (k : ℕ) (s : ℝ) := (share_mem k s).1
  have S (s : ℝ) (p : P) := (Summable.of_nonneg_of_le (fun k => mul_nonneg (o k s) (pos k s p))
    (fun k => by grw [mul_assoc, ← big k s, (share_mem k s).2]; exact pos ..) (hasSum_loss.mul_right (M * majorant p)).summable).hasSum
  let f (s : Icc (0 : ℝ) 1) (p : P) := ∑' k, share k s * B k s p + H p
  have up (s : Icc (0 : ℝ) 1) (p : P) : f s p ≤ ω p * b p + H p + 4 * E p := by
    have d : max (s - ω p) 0 ∈ Icc 0 1 := ⟨le_max_right .., max_le (by linarith [s.2.2, (hω p).1]) zero_le_one⟩
    have := hasSum_le (fun k => ?_) (S s p) ((((hasSum_share s.2).sub (hasSum_share d)).mul_right (b p)).add (hasSum_loss.mul_right (E p)))
    · dsimp only [f]; nlinarith [le_max_left (s - ω p) 0, hb p]
    have := hE p
    have := o k s
    grw [← (share_mem k s).2]
    obtain l | l := lt_or_ge (ω p + 2⁻¹ ^ (k + 1)) s
    · grw [far k s p l]; nlinarith [share_mono k (max_le (sub_le_self _ (hω p).1) s.2.1), hb p]
    · have z : share k (2⁻¹ ^ (k + 1)) = 0 := by
        rw [share, min_self, min_eq_left (pow_le_pow_of_le_one (by simp) (by norm_num) k.le_succ), sub_self]
      grw [le]; nlinarith [share_mono k (max_le (sub_le_iff_le_add'.2 l) (by positivity : (0 : ℝ) ≤ _)), hb p]
  have bdd (p : P) : BddAbove (range (f · p)) := ⟨_, forall_mem_range.2 (up · p)⟩
  refine ⟨fun p => ⨆ s, f s p, .of_nets (f := f) (fun s => ?_) (fun p => isLUB_ciSup (bdd p)) fun ε hε => ?_,
    fun p => abs_le.2 ⟨by linarith [ciSup_le (up · p)], ?_⟩⟩
  · obtain ⟨K, hK⟩ := hH.exists_size
    refine ((IsConvex.tsum (fun k => (conv k s).const_mul (o k s)) (fun k p => ?_)
      ((hasSum_loss.mul_right M).add ((hasSum_share s.2).mul_right K)).summable).add (hH.const_mul (sub_nonneg.2 s.2.2))).congr fun p => ?_
    · have := o k s
      have := pos k s p
      grw [Real.norm_eq_abs, abs_mul, abs_add_le, abs_of_nonneg (o k s), abs_of_nonneg this, hK.abs_le, mul_add]
      nth_grw 1 [(share_mem k s).2]; grw [big]; exact le_of_eq (by ring)
    · simp only [mul_add, ((S s p).add ((hasSum_share s.2).mul_right (H p))).tsum_eq, f]; ring
  · have c : Continuous fun s => ∑' k, share k s * (k + 1) * |M| :=
      continuous_tsum (by unfold share; fun_prop) (hasSum_loss.mul_right |M|).summable fun k s => by
        have := o k s; grw [Real.norm_of_nonneg (by positivity), (share_mem k s).2]
    obtain ⟨δ, hδ, U⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := 0) (b := 1)).uniformContinuousOn_of_continuous c.continuousOn) ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨(Finset.Iic (m + 1)).image fun j : ℕ => projIcc (0 : ℝ) 1 zero_le_one (j / (m + 1)), fun s p => ?_⟩
    have := s.2.1
    have l : ⌊s.1 * (m + 1)⌋₊ / (m + 1) ≤ s.1 := (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))
    have l' := (lt_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one (s.1 * (m + 1)))
    have mem : (⌊s.1 * (m + 1)⌋₊ / (m + 1) : ℝ) ∈ Icc 0 1 := ⟨by positivity, l.trans s.2.2⟩
    refine ⟨⟨_, mem⟩, Finset.mem_image.2 ⟨_, Finset.mem_Iic.2 (Nat.floor_le_of_le (by grw [s.2.2]; simp)), projIcc_of_mem _ mem⟩, ?_⟩
    have near := U s s.2 _ mem (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l)]; rw [add_div] at l'; linarith)
    dsimp only [f]
    generalize (⌊s.1 * (m + 1)⌋₊ / (m + 1) : ℝ) = t at l near
    have T (s : ℝ) := (Summable.of_nonneg_of_le (g := fun k => share k s * (k + 1) * |M|) (fun k => by have := o k s; positivity)
      (fun k => by grw [(share_mem k s).2]) (hasSum_loss.mul_right |M|).summable).hasSum
    have q := majorant_pos p
    have := hasSum_le (fun k => ?_) ((S s p).sub (S t p)) (((T s).sub (T t)).mul_right (majorant p))
    · nlinarith [(abs_lt.1 near).2]
    have := sub_nonneg.2 (share_mono k l)
    grw [mul_le_mul_of_nonneg_left (show B k s p ≤ B k t p from anti k p l) (o k s), ← sub_mul, big]; nth_grw 1 [le_abs_self M]; exact le_of_eq (by ring)
  have := hasSum_le (fun k => ?_) ((hasSum_share (hω p)).mul_right (b p)) ((S (ω p) p).add (hasSum_loss.mul_right (E p)))
  · linarith [show f ⟨_, hω p⟩ p = _ + _ from rfl, le_ciSup (bdd p) ⟨_, hω p⟩]
  have := hE p
  have := o k (ω p)
  grw [← (share_mem k (ω p)).2]
  obtain z | z := (hω p).1.eq_or_lt
  · simp [← z, share]
  · grw [near k p z]; linarith

end FormsAsCovers.Boundary.Half
