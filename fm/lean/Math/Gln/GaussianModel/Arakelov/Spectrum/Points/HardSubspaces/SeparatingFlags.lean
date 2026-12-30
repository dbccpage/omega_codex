import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.StackedSubspaces
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SubspaceOnBits

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Scales MeasureTheory Lin.Sub Filter Finset Function
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {c u : ℝ} {J k : ℕ}

def Gentle (T : ℕ) (Z : ℕ → L.Sub ι) (g : Mat (κ × ι) (κ × ι)) (v : ℝ) : Prop :=
  ∀ t < T, cross g (Z t) (Z t) ≤ v ∧ ∑ d ∈ range T, cross g (Z (t + d)) (Z t) ≤ T * v ^ 2 + 1 / T

structure Separates (c : ℝ) (r : Request) (T : ℕ) (Z : ℕ → L.Sub (Bits (2 ^ r.level))) : Prop where
  neutral (t) : Neutral (Z t)
  anti : Antitone Z
  far (t) : c ≤ cross (.pull Prod.swap) (Z t) (Z t)
  gentle (j) : r.k j ≤ 2 ^ r.level → Gentle T Z (r.g j) ((r.J + √(r.k j)) / √(2 ^ r.level))

variable (L c) in
def HasChains (j₀ : ℕ) : Prop := ∀ r : Request, j₀ ≤ r.level → ∀ T, ∃ Z : ℕ → L.Sub _, Separates c r T Z

theorem sum_posPart_le {ε : ℝ} (p : 0 < ε) (x : ℝ) (T : ℕ) : 2 * ε * ∑ d ∈ range T, max (x - d * ε) 0 ≤ max (x + ε) 0 ^ 2 := by
  induction T generalizing x with
  | zero => simp
  | succ T ih =>
    simp only [sum_range_succ', mul_add, Nat.cast_succ, add_one_mul, sub_add_eq_sub_sub_swap]; grw [ih]
    simp only [sub_add_cancel, Nat.cast_zero, zero_mul, sub_zero, max_def]; split_ifs <;> nlinarith

theorem sum_tail_le [Nonempty ι] {y z : SubspaceFlag₂ L ι} {m ε : ℝ} (h : measureRootMeanSquare (gap y z) ≤ u) (l : m ∈ Set.Icc 0 u) (p : 0 < ε) (T : ℕ) :
    ε * ∑ d ∈ range T, tail (gap y z) (d * ε - m) ≤ 3 * u ^ 2 + 2 * ε ^ 2 := by
  have i (d : ℕ) (_ : d ∈ range T) := integrable_tail y z (d * ε - m)
  simp only [tail]; rw [← integral_finsetSum _ i, ← integral_const_mul]
  refine (integral_mono (g := fun x => x ^ 2 + (m + ε) ^ 2) ((integrable_finsetSum _ i).const_mul _) (by fun_prop) fun x => ?_).trans ?_
  · have := sum_posPart_le p (x + m) T
    have : max (x + m + ε) 0 ^ 2 ≤ (x + m + ε) ^ 2 := by simp only [max_def]; split <;> nlinarith
    simp only [sub_sub_eq_add_sub]; linarith [sq_nonneg (x - (m + ε))]
  rw [integral_add (by fun_prop) (by fun_prop), ← measureRootMeanSquare_sq]
  simp only [integral_const, probReal_univ, one_smul]; nlinarith [measureRootMeanSquare_nonneg (gap y z), sq_nonneg (m - ε), l.1, l.2]

theorem disp_block_le_sqrt_of_long {g} {y : SubspaceFlag₂ L (Bits (2 ^ J))} (h : Long c g y) (o : k ≤ 2 ^ J) : exchangeDisplacement y (block 0 k) ≤ 1116 * (1 + √k) := by
  have a : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
    rcases h : Nat.clog 2 k with _ | j; · simp
    have := Nat.pow_lt_of_lt_clog (show j < Nat.clog 2 k by omega); omega
  have b : √2 ^ Nat.clog 2 k ≤ 2 * (1 + √k) := le_of_sq_le_sq (by rify at a; rw [sq_root]; nlinarith [Real.sq_sqrt k.cast_nonneg, Real.sqrt_nonneg k]) (by positivity)
  refine (disp_le_two_mul_of_subset y (T := block 0 (2 ^ Nat.clog 2 k)) ?_).trans (by linarith [h.upper (Nat.clog_le_of_le_pow o)])
  have := Nat.le_pow_clog one_lt_two k; grind

theorem exists_separates (p : 0 < c) : ∃ c' > (0 : ℝ), ∃ j₀, ∀ (L : Lin) [World L] (r : Request) (J) (y : SubspaceFlag₂ L _), (Neutral : Class L).HasSwaps →
    Long c (letters r J) y → j₀ ≤ r.level → r.level < J → ∀ T, ∃ Z : ℕ → L.Sub _, Separates c' r T Z := by
  have small (a : ℝ) {b : ℝ} (p : 0 < b) {n} (h : n ≠ 0) := ((tendsto_pow_atTop h).const_div_atTop a).eventually_le_const p
  obtain ⟨A, A0, hA⟩ := ((eventually_gt_atTop 0).and (small (109368 ^ 5) (b := c ^ 2 / 16) (by positivity) three_ne_zero)).exists
  obtain ⟨d, d0, hd⟩ : ∃ d > 0, A * d = c ^ 2 / 128 := ⟨c ^ 2 / 128 / A, by positivity, by field_simp⟩
  obtain ⟨K, K0, hK⟩ := ((eventually_gt_atTop 3000).and (small (109368 ^ 5) d0 four_ne_zero)).exists
  have Kp : 0 < K := by linarith
  obtain ⟨j₀, big⟩ := eventually_atTop.1 (eventually_le_root 576 p)
  refine ⟨d / (2 * K), by positivity, j₀, fun L _ r J y w h lo hi T => ?_⟩
  have o : 2 * 2 ^ r.level ≤ 2 ^ J := pow_succ' 2 _ ▸ Nat.pow_le_pow_right two_pos hi
  have close : Close (y.map (push (blockSwap (1 * 2 ^ r.level) (2 ^ r.level)))) y ((r.level + 1) * 9) := by simpa only [one_mul] using h.half r.level
  have thin := h.thin (a := 1) hi.le o close (by linarith [succ_le_root r.level])
  have far : c * √2 ^ r.level / 2 ≤ exchangeDisplacement y (block (1 * 2 ^ r.level) (2 ^ r.level)) := by
    rw [exchangeDisplacement, ex_block y o]; linarith [h.lower hi.le, big _ lo, close.symm.exchangeDisplacement_le_add (block 0 (2 ^ r.level))]
  have R0 : 0 < √2 ^ r.level := by positivity
  have e : √(2 ^ r.level) = √2 ^ r.level := by rw [← sq_root, Real.sqrt_sq R0.le]
  generalize √2 ^ r.level = R at *
  obtain ⟨X, n, anti, sw, up⟩ := exists_shifts w h.bounded h.neutral (Embedding.inr.trans (place ⟨Nat.zero_le _, o⟩)) (mul_pos Kp R0)
    (σ := fun i => K * R * min (i / (2 * T) : ℝ) 1) (fun _ _ _ => by beta_reduce; gcongr) fun i => ⟨by positivity, mul_le_of_le_one_right (by positivity) (by simp)⟩
  rw [range_place_inr] at sw
  refine ⟨X, n, anti, fun i => ?_, fun j k t lt => ?_⟩
  · generalize (block _ _ : Set (Fin (2 ^ J))) = S at thin far sw
    have a := Thin.rms_gap_sq_le_tail ((apart_base S).gap_eq y ▸ thin) (by rw [(apart_base S).gap_eq, (apart_base S).symm.gap_eq]) (mul_pos A0 R0)
    rw [(apart_base S).gap_eq, show (109368 * R) ^ 5 / (A * R) ^ 3 = 109368 ^ 5 / A ^ 3 * R ^ 2 by field_simp] at a
    replace a := (pow_le_pow_left₀ (by positivity) far 2).trans a; grw [hA] at a
    have b : 4 * d * R ≤ tail (ex y S) 0 := le_of_mul_le_mul_left (by linarith [congr($hd * R ^ 2), sq_nonneg (c * R)]) (mul_pos A0 R0)
    have t := (le_div_iff₀' (by positivity)).2 (thin _ (mul_pos Kp R0))
    grw [show (109368 * R) ^ 5 / (K * R) ^ 4 = 109368 ^ 5 / K ^ 4 * R by field_simp, hK] at t
    exact (div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (by linarith [sw i]) R0)
  have T0 : 0 < T := by omega
  have l : (j + 1 : ℝ) ≤ r.J := mod_cast j.2
  have j0 := j.1.cast_nonneg (α := ℝ)
  obtain ⟨v, v0, hv⟩ : ∃ v > 0, r.J + √(r.k j) = v * R := ⟨_, by have := j.pos; positivity, (div_mul_cancel₀ _ R0.ne').symm⟩
  rw [e, hv, mul_div_cancel_right₀ _ R0.ne']
  replace up := up (place ⟨k, o⟩) (r.g j) ((j + 1) * 9) (fun _ => rfl) (by simpa [letters, k, o, Lowers] using h.lowers j)
  rw [range_place_inl] at up
  have sum {ε} (p : 0 < ε) T : ε * ∑ d ∈ range T, tail (ex y (block 0 (r.k j))) (d * ε - (j + 1) * 9 / 2) ≤ _ :=
    sum_tail_le (u := 1116 * (v * R)) ((disp_block_le_sqrt_of_long h (by omega)).trans (by linarith)) ⟨by positivity, by linarith [Real.sqrt_nonneg (r.k j)]⟩ p T
  constructor
  · have a := sum (ε := 1116 * (v * R)) (by positivity) 1
    have b := up t t le_rfl
    simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_self, zero_sub, neg_div] at a b
    have := cross_nonneg (g := r.g j) (X := X t) (Y := X t)
    grw [← b, ← K0.le] at a
    exact le_of_mul_le_mul_left (a := v * R ^ 2) (by linarith [sq_nonneg (v * R)]) (by positivity)
  have a := sum (ε := K * R / (4 * T)) (by positivity) T
  have b : 2 * (K * R) * ∑ d ∈ range T, cross (r.g j) (X (t + d)) (X t) ≤ ∑ d ∈ range T, tail (ex y (block 0 (r.k j))) (d * (K * R / (4 * T)) - (j + 1) * 9 / 2) := by
    rw [mul_sum]; refine sum_le_sum fun d m => (up _ _ (by simp)).trans_eq (congrArg _ ?_)
    have z (i : ℕ) (l : i ≤ 2 * T) : min (i / (2 * T) : ℝ) 1 = i / (2 * T) := min_eq_left (div_le_one_of_le₀ (mod_cast l) (by positivity))
    rw [z _ (by grind), z _ (by omega)]; push_cast; ring
  grw [← b] at a
  have K2 : 3000 ^ 2 * (T * v) ^ 2 ≤ K ^ 2 * (T * v) ^ 2 := by gcongr
  field_simp at a ⊢
  exact le_of_mul_le_mul_left (a := K ^ 2) (by linarith [sq_nonneg K, sq_nonneg (T * v)]) (by positivity)

end GaussianFoundations.Points.Hardness
