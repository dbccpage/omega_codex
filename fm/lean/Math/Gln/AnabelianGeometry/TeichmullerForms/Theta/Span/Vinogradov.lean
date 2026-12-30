import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Finset Matrix
open scoped ENNReal NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L N H : ℕ}

def IsMajor (H : ℕ) (α : ZMod N) : Prop := ∃ n m : ℤ, n ≠ 0 ∧ |n| < H ∧ |m| < H ∧ α * n = m

open Classical in
theorem card_isMajor_le [NeZero N] : #{α : ZMod N | IsMajor H α} ≤ (2 * H) ^ 3 := by
  have hI : #(Ioo (-H : ℤ) H) ≤ 2 * H := by rw [Int.card_Ioo]; omega
  refine (card_le_card_of_surjOn (s := Ioo (-H : ℤ) H ×ˢ Ioo (-H : ℤ) H ×ˢ Ioo (-H : ℤ) H)
    (fun x => (((x.2.1 + N * x.2.2) / x.1 : ℤ) : ZMod N)) fun α hα => ?_).trans
      (by grw [card_product, card_product, hI, pow_three])
  obtain ⟨n, m, h₀, hn, hm, e⟩ := (mem_filter.1 hα).2
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m (α.val * n) N).1 (by simp [e])
  have hk' : |k| < H := by
    have h₁ := abs_sub (α.val * n) m
    have h₂ : (α.val : ℤ) < N := mod_cast α.val_lt
    rw [hk, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h₁
    by_contra! h
    nlinarith [abs_nonneg n, Int.natCast_nonneg α.val]
  exact ⟨(n, m, k), by simp [← abs_lt, hn, hm, hk'], by simp [← hk, h₀]⟩

structure IsBoxedGraph (L : ℕ) (γ : Matrix ι ι (ZMod N)) (S : Finset ((ι → ℤ) × (ι → ℤ))) : Prop where
  graph : ∀ x ∈ S, Int.cast ∘ x.1 = γ *ᵥ Int.cast ∘ x.2
  box : ∀ x ∈ S, ∀ y ∈ S, ∀ i, x.1 i / L = y.1 i / L ∧ x.2 i / L = y.2 i / L

theorem abs_sub_lt_of_div_eq {a b : ℤ} (hL : 0 < L) (h : a / L = b / L) : |a - b| < L := by
  have h₀ : (0 : ℤ) < L := mod_cast hL
  rw [show a - b = a % L - b % L by simp [Int.emod_def, h]]
  exact abs_sub_lt_of_nonneg_of_lt (a.emod_nonneg h₀.ne') (a.emod_lt_of_pos h₀) (b.emod_nonneg h₀.ne')
    (b.emod_lt_of_pos h₀)

theorem vinogradov_isMajor {γ : Matrix ι ι (ZMod N)} {S} (h : IsBoxedGraph L γ S) (hN : 2 * L ^ 2 ≤ N) (hH : 0 < H)
    (hHL : H ≤ L) (hS : 2 * L ^ Fintype.card ι < H * #S) (i j : ι) : IsMajor H (γ i j) := by
  have hL := hH.trans_le hHL
  have hL' : (0 : ℤ) < L := mod_cast hL
  have small {a : ℤ} (h₁ : (a : ZMod N) = 0) (h₂ : |a| < 2 * L ^ 2) : a = 0 :=
    Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h₁) (h₂.trans_le (mod_cast hN))
  have pigeonhole (φ : (ι → ℤ) × (ι → ℤ) → ℤ) (hφ : ∀ x ∈ S, ∀ y ∈ S, φ x / L = φ y / L) :
      ∃ x y, |φ x - φ y| < H ∧ x.2 j - y.2 j ≠ 0 ∧ |x.2 j - y.2 j| < L ∧ |x.1 i - y.1 i| < L ∧
        γ i j * (x.2 j - y.2 j : ℤ) = (x.1 i - y.1 i : ℤ) := by
    obtain ⟨x, hx, y, hy, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := S)
      (t := (Fintype.piFinset fun _ : {l // l ≠ j} => Ico (0 : ℤ) L) ×ˢ Icc (0 : ℤ) (L / H : ℕ))
      (f := fun x => (fun l => x.2 l % L, φ x % L / H)) (by
        refine Nat.lt_of_mul_lt_mul_left (a := H) (lt_of_le_of_lt ?_ hS)
        rw [card_product, Int.card_Icc, sub_zero, Int.toNat_natCast_add_one, mul_left_comm,
          ← pow_sub_one_mul (Fintype.card_pos_iff.2 ⟨j⟩).ne', mul_left_comm 2]
        exact mul_le_mul' (by simp) (by linarith [Nat.mul_div_le L H]))
      fun x _ => mem_product.2 ⟨Fintype.mem_piFinset.2 fun l =>
        mem_Ico.2 ⟨Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩,
        mem_Icc.2 ⟨Int.ediv_nonneg (Int.emod_nonneg _ hL'.ne') (by positivity),
          Int.ediv_le_ediv (mod_cast hH) (Int.emod_lt_of_pos _ hL').le⟩⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hbox := h.box x hx y hy
    have hoff (l) (hl : l ≠ j) : x.2 l = y.2 l := by simpa [Int.emod_def, (hbox l).2] using congrFun e₁ ⟨l, hl⟩
    have hcol (k) : γ k j * (x.2 j - y.2 j : ℤ) = (x.1 k - y.1 k : ℤ) := by
      have := congrFun (congrArg₂ (· - ·) (h.graph x hx) (h.graph y hy)) k
      simp only [← mulVec_sub, mulVec, dotProduct] at this
      rw [Fintype.sum_eq_single j fun l hl => by simp [hoff l hl]] at this
      simpa using this.symm
    refine ⟨x, y, by simpa [Int.emod_def, hφ x hx y hy] using abs_sub_lt_of_div_eq hH e₂, fun h₀ => hne ?_,
      abs_sub_lt_of_div_eq hL (hbox j).2, abs_sub_lt_of_div_eq hL (hbox i).1, hcol i⟩
    ext l
    · exact sub_eq_zero.1 (small (by rw [← hcol, h₀]; simp) (by nlinarith [abs_sub_lt_of_div_eq hL (hbox l).1]))
    · rcases eq_or_ne l j with rfl | hl
      exacts [sub_eq_zero.1 h₀, hoff l hl]
  obtain ⟨x, y, a₁, a₂, a₃, a₄, a₅⟩ := pigeonhole (·.2 j) fun x hx y hy => (h.box x hx y hy j).2
  obtain ⟨x', y', b₁, b₂, b₃, b₄, b₅⟩ := pigeonhole (·.1 i) fun x hx y hy => (h.box x hx y hy i).1
  generalize x.2 j - y.2 j = n, x.1 i - y.1 i = m, x'.2 j - y'.2 j = n', x'.1 i - y'.1 i = m' at *
  have e := congrArg abs <| sub_eq_zero.1 <| small (a := n * m' - n' * m) (by push_cast; rw [← a₅, ← b₅]; ring) <| by
    grw [abs_sub, abs_mul, abs_mul]
    linarith [mul_lt_mul'' a₃ b₄ (abs_nonneg _) (abs_nonneg _), mul_lt_mul'' b₃ a₄ (abs_nonneg _) (abs_nonneg _)]
  rw [abs_mul, abs_mul] at e
  by_cases! hm : |m| < H
  · exact ⟨n, m, a₂, a₁, hm, a₅⟩
  exact ⟨n', m', b₂, not_le.1 fun hn =>
    (mul_lt_mul'' (a₁.trans_le hn) (b₁.trans_le hm) (abs_nonneg _) (abs_nonneg _)).ne e, b₁, b₅⟩

variable (ι) in
theorem exists_share_moment (c : ℕ) : ∃ r ≠ 0, ∃ C : ℝ, ∀ (L N : ℕ) [NeZero N], 0 < L → 2 * L ^ 2 ≤ N →
    N ≤ c * L ^ 2 → ∃ t : Matrix ι ι (ZMod N) → ℝ≥0, ∑ γ, (t γ : ℝ) ^ r ≤ C ∧
      ∀ γ S, IsBoxedGraph L γ S → #S ≤ t γ * L ^ Fintype.card ι := by
  classical
  obtain ⟨e, he⟩ : ∃ e, e = Fintype.card ι * Fintype.card ι := ⟨_, rfl⟩
  refine ⟨3 * e + 2, by simp, ∑' H : ℕ, (c + 8) ^ e * 4 ^ (3 * e + 2) * ((H : ℝ) ^ 2)⁻¹, fun L N _ hL hN hc => ?_⟩
  have ex (γ : Matrix ι ι (ZMod N)) : ∃ H, 1 < H ∧ ∀ i j, H ≤ L → IsMajor H (γ i j) :=
    ⟨L + 1, by omega, by simp⟩
  refine ⟨fun γ => 4 / Nat.find (ex γ), ?_, fun γ S h => ?_⟩
  · push_cast
    rw [sum_comp (fun H : ℕ => (4 / H : ℝ) ^ (3 * e + 2)) fun γ => Nat.find (ex γ)]
    refine (sum_le_sum fun H _ => ?_).trans
      (((Real.summable_nat_pow_inv.2 one_lt_two).mul_left _).sum_le_tsum _ fun _ _ => by positivity)
    rcases H.eq_zero_or_pos with rfl | hH
    · simp
    have h₁ : #{α : ZMod N | H ≤ L → IsMajor H α} ≤ (c + 8) * H ^ 3 := by
      rcases le_or_gt H L with h | h
      · simp only [h, true_imp_iff]
        exact card_isMajor_le.trans (by ring_nf; omega)
      · refine (card_le_univ _).trans ((ZMod.card N).trans_le (hc.trans ?_))
        gcongr <;> omega
    have h₂ : #{γ | Nat.find (ex γ) = H} ≤ ((c + 8) * H ^ 3) ^ e := by
      grw [← h₁]
      refine (card_le_card_of_injOn Matrix.of.symm
        (t := Fintype.piFinset fun _ => Fintype.piFinset fun _ => {α : ZMod N | H ≤ L → IsMajor H α})
        (fun γ hγ => ?_) Matrix.of.symm.injective.injOn).trans (by simp [he, pow_mul])
      simpa using ((mem_filter.1 hγ).2 ▸ Nat.find_spec (ex γ)).2
    grw [nsmul_eq_mul, h₂]
    apply le_of_eq; push_cast; rw [mul_pow, div_pow]; field_simp; ring
  have h₁ := (Nat.find_spec (ex γ)).1
  obtain ⟨H, hH⟩ := Nat.exists_eq_add_one.2 (one_pos.trans h₁)
  have : H * #S ≤ 2 * L ^ Fintype.card ι := not_lt.1 fun hS => by
    have key := fun i j hHL => vinogradov_isMajor h hN (by omega) hHL hS i j
    refine Nat.find_min (ex γ) (m := H) (by omega) ⟨not_le.1 fun h₂ => ?_, key⟩
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · have := Nat.mul_le_mul h₂ S.card_le_one_of_subsingleton
      rw [Fintype.card_eq_zero, pow_zero] at hS; omega
    · obtain ⟨n, -, h₃, h₄, -⟩ := key i i (by omega)
      have := abs_pos.2 h₃; omega
  rw [div_mul_eq_mul_div, hH, le_div_iff₀ (by positivity)]
  norm_cast; nlinarith

omit [DecidableEq ι] in
theorem tsum_graph_le {γ : Matrix ι ι (ZMod N)} {B : ℝ≥0} (h : ∀ S, IsBoxedGraph L γ S → #S ≤ B)
    (u : (ι → ℤ) → ℝ≥0∞) :
    ∑' x : (ι → ℤ) × (ι → ℤ), (if Int.cast ∘ x.1 = γ *ᵥ Int.cast ∘ x.2 then u (x.1 · / L) * u (x.2 · / L) else 0) ≤
      B * (∑' k, u k) ^ 2 := by
  have e : B * (∑' k, u k) ^ 2 = ∑' k : (ι → ℤ) × (ι → ℤ), B * (u k.1 * u k.2) := by
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.tsum_mul_right, sq]
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  rw [← sum_filter, e, sum_comp (fun k : (ι → ℤ) × (ι → ℤ) => u k.1 * u k.2)
    fun x : (ι → ℤ) × (ι → ℤ) => ((x.1 · / L), (x.2 · / L))]
  refine (sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _)
  rw [nsmul_eq_mul]
  gcongr
  refine ENNReal.coe_le_coe.2 (h _ ⟨fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2, fun x hx y hy i => ?_⟩)
  exact (Prod.mk.inj ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)).imp (congrFun · i) (congrFun · i)

end MainClauses.AnabelianReciprocity.Forms.Theta.Span
