import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.DoubleCounting
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {v : ℕ × G} {y : GaussianFoundations.Flag (W.Sub Unit)} {η R : ℝ}

theorem card_le_sum (good : ∀ q ∈ S, Q.Good q) : S.card ≤ 2 * ∑ q ∈ S, log q := by
  linarith [nsmul_eq_mul S.card (1 / 2 : ℝ) ▸ S.card_nsmul_le_sum _ _ fun q m => half_le_log (good q m)]

theorem exists_square {P h : ℝ} (big : 1 / 2 ≤ P) (pos : 0 < h) (le : h ≤ 1 / 2) (c : ℝ) : ∃ N, ∀ i : ℕ × G,
    Thin (per 0 P N h i) ∧ Q.slack c (per 0 P N h i) ≤ h * (Q.cost * (1 + log (4 / h)) + c) := by
  have p0 : 0 < P := by linarith
  have n : (0 : ℝ) < ⌈P / h⌉₊ := by positivity
  have up : P / ⌈P / h⌉₊ ≤ h := (div_le_comm₀ n pos).2 (Nat.le_ceil _)
  refine ⟨_, fun i => ⟨per_thin (div_pos p0 n) (up.trans le) pos le 0 i, ?_⟩⟩
  have : log (2 / (P / ⌈P / h⌉₊)) ≤ log (4 / h) := log_le_log (by positivity) <| by
    rw [div_div_eq_mul_div, div_le_iff₀ p0]
    linarith [Nat.ceil_lt_add_one (div_pos p0 pos).le, (one_le_div pos).2 (le.trans big), div_mul_comm 4 h P]
  have c0 := zero_le_one.trans Q.cost_one_le_constant
  rw [per_slack]
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg c0 pos.le), mul_le_mul_of_nonneg_left up c0]

private theorem depth_bounded (k : MarkedAt K.Split Q.Good S C) (k' : MarkedAt K.Split Q.Good S C') (n : ∀ v, Neutral (C v))
    (n' : ∀ v, Neutral (C' v)) (ny : Neutral y) (a0 : 0 < a) (cap : y ∈ Set.Icc (GaussianFoundations.Flag.const (-a)) (GaussianFoundations.Flag.const a)) (r : 0 ≤ R) {c' : ℝ} (f : Q.Frame S p v.1 c')
    (le : 1 + log v.1 + ∑ q ∈ S, log q + log (2 + R / a) ≤ c)
    (agree : ∀ σ, (K.Split v.1 → σ = 1) → Q.Agree v (fun v => clip (C v) (-R) R) (fun v => clip (C' v) (-R) R) σ η) (hs : 0 < s) (σ : G) :
    J (v.1, v.2 * σ) (translateAverage (fun v => clip (C' v) (-R) R) s σ) ((s : ℝ) • y) -
      J (v.1, v.2 * σ) (translateAverage (fun v => clip (C v) (-R) R) s σ) ((s : ℝ) • y) ≤
        s * a * (3 * η + 4 * a + 8 * (a / log v.1) * (Q.cost * (16 * c) + c')) := by
  have P := half_le_log f.snd
  have P0 := log_pos f.snd
  have s0 := S.card.cast_nonneg (α := ℝ)
  obtain ⟨β, b, e⟩ : ∃ β > 0, 8 * (S.card + 1) * (2 * a + R) * β = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have ba := mul_pos b a0
  have br := mul_nonneg b.le r
  have g := (fibreAt (Q.place v)).grade_red
  have scale {y : GaussianFoundations.Flag (W.Sub Unit)} {a : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-a)) (GaussianFoundations.Flag.const a)) : ((β : ℝ) • GaussianFoundations.Flag.shift y (-a)) ∈ Set.Icc (GaussianFoundations.Flag.const (-(β * (2 * a)))) (GaussianFoundations.Flag.const 0) := by
    exact FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (FiniteCoverTheory.Flags.InCap.shift h (-a)) b.le) (by linarith) (by simp)
  have small {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (k : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) :
      Q.Smaller S (β * (2 * (2 * a + R))) (squash S R β C) := by
    have m := small_squash k n r b.le (by linarith [mul_nonneg s0 ba.le])
    refine ⟨m.toMarkedAt, m.neutral, by positivity, by linarith, fun w => ?_⟩
    by_cases h : w.1 ∈ S
    · rw [squash, ite_eq_left h]; exact FiniteCoverTheory.Flags.InCap.mono (scale (clip_mem_Icc_const _ (neg_le_self r))) (by linarith) le_rfl
    · rw [m.zero w h]; exact ⟨anchor_nonpos (by linarith), by simp⟩
  obtain ⟨N, th⟩ := exists_square (Q := Q) P (h := β * (2 * a) / log v.1) (by positivity)
    ((div_le_iff₀ P0).2 (by linarith [mul_nonneg s0 ba.le, mul_nonneg s0 br])) c'
  have lg : 1 + log (4 / (β * (2 * a) / log v.1)) ≤ 16 * c := by
    rw [show 4 / (β * (2 * a) / log v.1) = 16 * log v.1 * (S.card + 1) * (2 + R / a) by field_simp; linarith,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) P0.ne']
    linarith [log_le_sub_one_of_pos (x := 16) (by positivity), log_le_sub_one_of_pos P0, card_le_sum k.good,
      log_le_sub_one_of_pos (x := S.card + 1) (by positivity), log_nonneg (x := 2 + R / a) (by linarith [div_nonneg r a0.le])]
  have key := (small k n).J_sub_le (small k' n') f (neutral_dil b.le (neutral_shift _ ny)) (scale cap) (by linarith) (η := β * η)
    (ς := β * (2 * a) / log v.1 * (Q.cost * (16 * c) + c')) (div_mul_cancel₀ _ P0.ne')
    (fun i => ⟨(th i).1, (th i).2.trans (by have := Q.cost_one_le_constant; gcongr)⟩) (fun σ h s hs => by
      simp only [translateAverage_squash k r b hs, translateAverage_squash k' r b hs, map_smul_of_isSpec g, map_shift_of_isSpec g, dist_dil_all, dist_shift, max_eq_left b.le]
      exact mul_le_mul_of_nonneg_left (agree σ h _ (mul_pos hs b)) b.le) (div_pos hs b) σ
  rw [translateAverage_squash k r b (div_pos hs b), translateAverage_squash k' r b (div_pos hs b), GaussianFoundations.Flag.smul_smul _ (div_pos hs b).le b.le, div_mul_cancel₀ _ b.ne',
    J_dil _ _ _ b.le, J_dil _ _ _ b.le, GaussianFoundations.Flag.smul_shift _ hs.le, J_shift, J_shift, div_div_eq_mul_div, div_le_iff₀ hs,
    mul_div_assoc, mul_div_assoc] at key
  have l := (sub_le_gap ..).trans ((gap_le_dist (by simpa using g.total_eq) _ _).trans
    ((dist_comm ..).trans_le (agree 1 (fun _ => rfl) s hs)))
  simp only [mean_map_of_isSpec g, len_translateAverage (k.clip r).isMarking hs, len_translateAverage (k'.clip r).isMarking hs] at l key
  refine le_of_mul_le_mul_left ?_ (pow_pos b 2)
  linarith [mul_le_mul_of_nonneg_left l (a := β ^ 2 * s * a) (by positivity)]

theorem scaling (Q : Surface K) : Q.Scaling where
  norm_translateAverage := norm_translateAverage
  pair_translateAverage σ _ k n := pair_translateAverage σ k n
  cross := cross
  depth := by
    obtain ⟨κ, κ1, frame⟩ := Q.exists_frame
    refine ⟨12 + 8 * (Q.cost * 16 + κ), fun {S C C' y v a R c η s} σ k k' n n' ny a0 cap t t' g out hs le agree => ?_⟩
    wlog h : J (v.1, v.2 * σ) (translateAverage C s σ) ((s : ℝ) • y : GaussianFoundations.Flag _) ≤ J (v.1, v.2 * σ) (translateAverage C' s σ) ((s : ℝ) • y : GaussianFoundations.Flag _) generalizing C C'
    · rw [abs_sub_comm]
      exact this k' k n' n t' t (fun σ h s hs => (dist_comm ..).trans_le (agree σ h s hs)) (le_of_not_ge h)
    have l0 := log_nonneg (x := 2 + R / a) (by linarith [div_nonneg t.1 a0.le])
    obtain ⟨p, f⟩ := frame (c := c) k.good g out (by linarith)
    have near {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (k : MarkedAt K.Split Q.Good S C) (t : Tails C R a) {s} (hs : 0 < s) (σ) :=
      (dist_translateAverage_le k.isMarking (k.clip t.1).isMarking hs σ).trans t.2
    have gr := (fibreAt (Q.place v)).grade_red
    have key := depth_bounded k k' n n' ny a0 cap t.1 f.symm le (η := a + η + a) (fun σ h s hs => (dist_triangle4 _ _ _ _).trans
      (add_le_add_three ((dist_map_le_of_isSpec gr _ _).trans ((dist_comm ..).trans_le (near k t hs σ))) (agree σ h s hs)
        ((dist_map_le_of_isSpec gr _ _).trans (near k' t' hs σ)))) hs σ
    have err {x x' : GaussianFoundations.Flag (W.Sub Unit)} (d : dist x x' ≤ a) := abs_le.1 ((abs_J_sub_left (v.1, v.2 * σ) x x' ((s : ℝ) • y : GaussianFoundations.Flag _)).trans
      (mul_le_mul d ((GaussianFoundations.Flag.norm_smul y hs.le).trans_le (mul_le_mul_of_nonneg_left (size_le_of_inCap cap a0.le) hs.le)) (GaussianFoundations.Flag.norm_nonneg _) a0.le))
    have e0 : 0 ≤ η := dist_nonneg.trans (agree 1 (fun _ => rfl) s hs)
    have big : a ≤ a * c / log v.1 := (le_div_iff₀ (log_pos g)).2 (mul_le_mul_of_nonneg_left
      (by linarith [card_le_sum k.good, S.card.cast_nonneg (α := ℝ)]) a0.le)
    have c1 := Q.cost_one_le_constant
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    rw [mul_div_right_comm] at big ⊢
    linarith [(err (near k t hs σ)).1, (err (near k' t' hs σ)).2, mul_le_mul_of_nonneg_left big (mul_pos hs a0).le,
      show 0 ≤ (9 + 8 * (Q.cost * 16 + κ)) * s * a * η by positivity]

end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
