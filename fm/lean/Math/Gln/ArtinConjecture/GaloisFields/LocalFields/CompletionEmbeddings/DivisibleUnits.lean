import Mathlib
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZeroTopology Topology WithZero
noncomputable section
namespace ArtinGaloisProofs.CompletionEmbeddingUniformizer

section gen
variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma ball_mul {r : ℝ} (hr : r ≤ 1) {x y : L} (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) :
    ‖x * y - 1‖ ≤ r := by
  have hy1 : ‖y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (y - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (hy.trans hr) le_rfl)
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy1).trans hx

lemma ball_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {x : L} (hx : ‖x - 1‖ ≤ r) (i : ℕ) :
    ‖x ^ i - 1‖ ≤ r := by
  induction i with
  | zero => simpa using hr0
  | succ i ih => rw [pow_succ]; exact ball_mul hr ih hx

lemma key {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {s s' : L} (hs : ‖s - 1‖ ≤ r) (hs' : ‖s' - 1‖ ≤ r)
    (n : ℕ) : ‖(n : L) - ∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i)‖ ≤ r := by
  have e : (n : L) - ∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i) =
      ∑ i ∈ Finset.range n, (1 - s ^ i * s' ^ (n - 1 - i)) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun i _ => ?_
  rw [← norm_neg, neg_sub]
  exact ball_mul hr (ball_pow hr0 hr hs i) (ball_pow hr0 hr hs' _)

theorem root [CompleteSpace L] {n : ℕ} (hn : ‖(n : L)‖ = 1) {t : L} (ht : ‖t - 1‖ < 1) :
    ∃ s : L, s ^ n = t := by
  set r := ‖t - 1‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := ht.le
  have hn0 : (n : L) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  set ni : L := (n : L)⁻¹ with hni
  have hinv : (n : L) * ni = 1 := mul_inv_cancel₀ hn0
  have hnin : ‖ni‖ = 1 := by rw [hni, norm_inv, hn, inv_one]
  let S : Set L := {s | ‖s - 1‖ ≤ r}
  have hSc : IsClosed S :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := ⟨⟨1, by simp [S, hr0]⟩⟩
  have geom : ∀ x y : L, (x - y) * ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) = x ^ n - y ^ n := by
    intro x y; rw [mul_comm]; exact geom_sum₂_mul x y n
  let T : S → S := fun s => ⟨s.1 - (s.1 ^ n - t) * ni, by
    show ‖_ - 1‖ ≤ r
    have g := geom s.1 1
    have e : s.1 - (s.1 ^ n - t) * ni - 1 =
        ((s.1 - 1) * ((n : L) - ∑ i ∈ Finset.range n, s.1 ^ i * 1 ^ (n - 1 - i)) + (t - 1)) * ni := by
      linear_combination (-(s.1 - 1)) * hinv + ni * g
    rw [e, norm_mul, hnin, mul_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (s.2.trans hr1)).trans
      (key hr0 hr1 s.2 (by simp [hr0]) n)⟩
  have hT : ContractingWith (⟨r, hr0⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.1 ht, LipschitzWith.of_dist_le_mul fun s s' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have g := geom s.1 s'.1
    have e : (T s).1 - (T s').1 =
        (s.1 - s'.1) * ((n : L) - ∑ i ∈ Finset.range n, s.1 ^ i * s'.1 ^ (n - 1 - i)) * ni := by
      show s.1 - (s.1 ^ n - t) * ni - (s'.1 - (s'.1 ^ n - t) * ni) = _
      linear_combination (-(s.1 - s'.1)) * hinv + ni * g
    rw [e, norm_mul, norm_mul, hnin, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (key hr0 hr1 s.2 s'.2 n) (norm_nonneg _)
  have hfix := congrArg Subtype.val hT.fixedPoint_isFixedPt.eq
  refine ⟨(hT.fixedPoint T).1, ?_⟩
  have h0 : ((hT.fixedPoint T).1 ^ n - t) * ni = 0 := by
    simp only [T] at hfix; linear_combination -hfix
  rcases mul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (inv_ne_zero hn0)

lemma exists_ell : ∃ l : ℕ, 2 ≤ l ∧ ‖(l : L)‖ = 1 := by
  by_contra hc
  push Not at hc
  have h2 : ‖((2 : ℕ) : L)‖ < 1 := lt_of_le_of_ne (IsUltrametricDist.norm_natCast_le_one L 2) (hc 2 le_rfl)
  have h3 : ‖((3 : ℕ) : L)‖ < 1 := lt_of_le_of_ne (IsUltrametricDist.norm_natCast_le_one L 3) (hc 3 (by norm_num))
  have e : (1 : L) = ((3 : ℕ) : L) + -((2 : ℕ) : L) := by push_cast; ring
  have := (IsUltrametricDist.norm_add_le_max ((3 : ℕ) : L) (-((2 : ℕ) : L))).trans_lt (by rw [norm_neg]; exact max_lt h3 h2)
  rw [← e, norm_one] at this
  exact lt_irrefl _ this

theorem roots [CompleteSpace L] {t : L} (ht : ‖t - 1‖ < 1) :
    ∃ l : ℕ, 2 ≤ l ∧ ∀ k : ℕ, ∃ s : L, s ^ (l ^ k) = t := by
  obtain ⟨l, hl, hn⟩ := exists_ell (L := L)
  exact ⟨l, hl, fun k => root (by push_cast; rw [norm_pow, hn, one_pow]) ht⟩
end gen

lemma val_eq_one {L : Type*} [Field L] [Valued L ℤᵐ⁰] {l : ℕ} (hl : 2 ≤ l) {z : L} (hz : z ≠ 0)
    (h : ∀ k : ℕ, ∃ s : L, s ^ (l ^ k) = z) : Valued.v z = 1 := by
  have hv : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  set m := WithZero.log (Valued.v z) with hm
  obtain ⟨s, hs⟩ := h m.natAbs
  obtain ⟨N, hN⟩ : ∃ N, N = l ^ m.natAbs := ⟨_, rfl⟩
  rw [← hN] at hs
  have hsv : Valued.v s ≠ 0 := by
    intro h0; apply hv; rw [← hs, map_pow, h0, zero_pow (by rw [hN]; exact pow_ne_zero _ (by omega))]
  have e : m = (N : ℤ) * WithZero.log (Valued.v s) := by
    have := congrArg (fun x => WithZero.log (Valued.v x)) hs
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul] at this
    rw [hm, ← this]
  have hlt : m.natAbs < N := hN ▸ Nat.lt_pow_self (by omega)
  have ha : WithZero.log (Valued.v s) = 0 := by
    by_contra ha
    have := congrArg Int.natAbs e
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    have h1 : 1 ≤ (WithZero.log (Valued.v s)).natAbs := Int.natAbs_pos.2 ha
    have := Nat.le_mul_of_pos_right N h1
    omega
  rw [ha, mul_zero] at e
  rw [← WithZero.exp_log hv, ← hm, e]; rfl

end ArtinGaloisProofs.CompletionEmbeddingUniformizer
