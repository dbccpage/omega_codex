import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.SingleAtom

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real
open BallForms (gauss)

variable {n : ℕ}

theorem abs_bell_sub_le {a a' y : ℝ} (ha : 0 ≤ a) (h : |a - a'| ≤ y) (hy : y ≤ 1) :
    |exp (-π * a ^ 2) - exp (-π * a' ^ 2)| ≤ π * exp 12 * y * exp (-π * (a / 2) ^ 2) := by
  have y0 := (abs_nonneg _).trans h
  obtain ⟨l, l'⟩ := abs_le.1 (h.trans hy)
  have h₁ := (convex_Iic (-π * (a ^ 2 - 2 * a))).norm_image_sub_le_of_norm_deriv_le (f := exp) (C := exp (-π * (a ^ 2 - 2 * a)))
    (x := -π * a' ^ 2) (y := -π * a ^ 2) (by simp) (by simp)
    (by simp [pi_pos]; nlinarith [sq_nonneg (a - a')]) (by simpa [pi_pos])
  have h₂ : |a + a'| ≤ exp (2 * a) := le_trans (abs_le.2 ⟨by linarith, by linarith⟩) (add_one_le_exp _)
  have h₃ : exp (-π * (a ^ 2 - 2 * a)) * exp (2 * a) ≤ exp 12 * exp (-π * (a / 2) ^ 2) := by
    simp only [← exp_add, exp_le_exp]
    nlinarith [pi_gt_three, pi_le_four, sq_nonneg a, sq_nonneg (a - 20 / 9)]
  refine h₁.trans ?_
  grw [show -π * a ^ 2 - -π * a' ^ 2 = -(π * (a - a') * (a + a')) by ring, norm_neg, norm_eq_abs, abs_mul, abs_mul, abs_of_pos pi_pos, h, h₂]
  linear_combination π * y * h₃

variable (n) in
theorem exists_first_term : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M : ℕ} [NeZero M] {w ν τ k : ℝ} {t φ}, Sparse c ν → 1 ≤ w → 8 * w ≤ k → k ≤ M →
    spread c τ ≤ w → B.Apart τ M w k → B.size τ t = 1 → ∀ b, ‖b‖ ≤ 2 * w → φ = bump (round _ w) M (vec b 0) → ∀ r,
    |c.mass 1 r φ - c.mass 1 r (Test.translate (B.atom t) φ) - lack ((r - τ) / c.z) * smear c r φ 0| ≤ C * (w / k * ν) * exp (-|r - τ| / c.z) ∧
      lack ((r - τ) / c.z) * (c.mass 1 r φ - smear c r φ 0) ≤ C * (w / k * ν) * exp (-|r - τ| / c.z) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_tail n
  refine ⟨max (4 * C) (max (π * exp 12 * 2 ^ n * 3) (π * 3)), by positivity, fun {c} B M _ w ν τ k t φ S w1 wk kM sp ap ht b hb eφ r => ?_⟩
  have hw : 0 < w := by linarith
  have hk : 0 < k := by linarith
  have ν1 := S.one_le
  have β := isBump_round (E := Euc (Fin n)) hw
  have size : B.size r t = exp (-((r - τ) / c.z)) := by rw [B.size_eq r τ, ht]; ring_nf
  have lack0 := lack_nonneg ((r - τ) / c.z)
  obtain l | l := le_total r τ
  · have one {t} (ht : B.size τ t ≤ 1) : |c.mass 1 r (Test.translate (B.atom t) φ) - exp (-π * B.size r t ^ 2) * smear c r φ 0| ≤
        2 * C * (w / k * ν) * exp ((r - τ) / c.z) := by
      have := H B (k := k / 2) {t} hw (β.lives M (B.atom t + vec b 0)) sp (ap.one hw (by linarith)) (by linarith) (fun t' ne m => ?_) l
      · rw [bump_add, ← eφ, Finset.sum_singleton, Blurred.share] at this
        grw [← smear_translate (u := B.atom t), add_zero, this, ← w1, ← ν1]
        exact le_of_eq (by field_simp)
      refine (ap (t' - t) (by simpa [sub_eq_zero] using ne) (by simpa using m)).imp (fun h => by linarith [B.size_sub_le τ t' t]) fun h => ?_
      simp only [map_sub, map_add, map_zero, sub_zero, real_vec, ← sub_sub] at h ⊢
      nlinarith only [h, hb, hw, wk, w1, norm_le_insert' (real (B.atom t') - real (B.atom t)) b]
    have h₀ := abs_le.1 (one (t := 0) (by simp))
    have h₁ := abs_le.1 (one ht.le)
    rw [show Test.translate (B.atom 0) φ = φ by ext; simp, show exp (-π * B.size r 0 ^ 2) = 1 by simp, one_mul] at h₀
    grw [peak_of_le l, ← le_max_left]
    refine ⟨by rw [lack, ← size, abs_le]; constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2], ?_⟩
    grw [h₀.2, lack_le_one, one_mul, show (2 : ℝ) ≤ 4 by norm_num]
  have pos (x) : 0 ≤ φ x := eφ ▸ β.bump_nonneg _ x
  have sm : Lives M w (vec b 0) φ := eφ ▸ β.lives M _
  have rest (r) : c.mass 1 r φ - smear c r φ 0 ≤ 3 * (w / k * ν) := by
    refine (le_of_abs_le (S.le (M := M) (w := 3 * w) r (by linarith) (by linarith) ⟨sm.1, fun z => sm.mem z, fun {x} z => ?_⟩)).trans ?_
    · rw [map_zero, sub_zero]
      linarith [norm_le_insert' (real x) b, real_vec b 0 ▸ sm.near z]
    · grw [← kM, mul_div_assoc, mul_assoc]
  have e : (τ - r) / c.z = -((r - τ) / c.z) := by ring
  have s0 : 0 ≤ (r - τ) / c.z := div_nonneg (sub_nonneg.2 l) c.z_nonneg
  grw [peak_of_ge l, ← le_max_right, e]
  refine ⟨?_, by grw [rest, lack_le s0, ← le_max_right]; linarith⟩
  have := (hasSum_ite_sub_hasSum ((B.hasSum r φ).sub (B.hasSum_translate r φ t)) 0).norm_le_of_bounded
    ((hasSum_ite_sub_hasSum (B.hasSum (r + c.z * log 2) φ) 0).mul_left (π * exp 12 * B.size r t * 2 ^ n)) fun t' => ?_
  · rw [B.share_zero, B.share_zero, add_zero, size, map_zero] at this
    grw [rest (r + _)] at this
    grw [← le_max_left, lack]
    exact le_of_eq_of_le (congrArg abs (by ring)) (this.trans_eq (by ring))
  split_ifs
  · simp
  have half : B.size (r + c.z * log 2) t' = B.size r t' / 2 := by
    rw [B.size_eq r (r + c.z * log 2) t', add_sub_cancel_left, mul_div_cancel_left₀ _ B.z_pos.ne', exp_log two_pos]; ring
  have near : |B.size r t' - B.size r (t + t')| ≤ B.size r t := by
    simp only [Blurred.size, ← mul_sub, abs_mul, abs_exp]
    grw [abs_norm_sub_norm_le]
    simp
  have := smear_nonneg (c := c) (r := r) pos (B.atom t')
  have := B.size_nonneg r t
  grw [Blurred.share, Blurred.share, half, ← sub_mul, norm_mul, norm_of_nonneg (smear_nonneg pos _), norm_eq_abs,
    abs_bell_sub_le (B.size_nonneg r t') near (by simpa [size]), smear_le B.z_pos pos (le_add_of_nonneg_right (mul_nonneg c.z_nonneg (by positivity))) le_rfl]
  linarith

variable (n) in
theorem exists_exact : ∃ C > 0, ∀ {c : Chain n} (B : Blurred c) {M : ℕ} [NeZero M] {w ν τ k : ℝ} {t}, Sparse c ν → 1 ≤ w → 8 * w ≤ k → k ≤ M →
    spread c τ ≤ w → B.Apart τ M w k → B.size τ t = 1 → c.G (gap (round _ w) M (B.atom t)) ≤ single c w τ + C * (w / k) * (ν * c.z) ∧
    ∀ b, ‖b‖ ≤ 2 * w → max (c.G (gap (round _ w) M (B.atom t + vec (-b) 0))) (single c w τ) ≤
      c.G (gap (round _ w) M (B.atom t + vec b 0)) + C * (w / k) * (ν * c.z) := by
  obtain ⟨C, hC, H⟩ := exists_first_term n
  refine ⟨4 * C, by positivity, fun {c} B M _ w ν τ k t S w1 wk kM sp ap ht => ?_⟩
  replace H (b hb r) := H B S w1 wk kM sp ap ht b hb rfl r
  simp only [← bump_add, abs_le] at H
  have hw : 0 < w := by linarith
  have hk : 0 < k := by linarith
  have ν1 := S.one_le
  have p := B.z_pos
  have β := isBump_round (E := Euc (Fin n)) hw
  have T {b} (hb : ‖b‖ ≤ 2 * w) := hasTotal_gap (M := M) (u := B.atom t + vec b 0) c 1 β <| by_contra fun z => by
    have near := (β.lives ..).near z
    obtain h | h := ap t (by rintro rfl; simp at ht) (by simpa using (β.lives ..).mem z)
    · linarith
    simp only [map_zero, sub_zero, zero_sub, norm_neg, map_add, real_vec] at h near
    nlinarith only [h, near, hb, hw, wk, w1, norm_le_add_norm_add (real (B.atom t)) b]
  refine ⟨?_, fun b hb => max_le ?_ ?_⟩
  · have h0 : ‖(0 : Euc (Fin n))‖ ≤ 2 * w := by simp [hw.le]
    have := (T h0).le_peak (τ := τ) (K := 2 * C * (w / k * ν)) (hasTotal_single p hw τ) p fun r => by
      obtain ⟨⟨h, h'⟩, -⟩ := H 0 h0 r
      simp only [vec_zero, smear_bump, gap_eq, map_sub] at h h' ⊢
      linarith
    rw [vec_zero, add_zero, tailPart_gap_eq_zero_of_mem_core (B.mem_core t)] at this
    linarith
  · have e : vec (-b) 0 = -vec b 0 := by rw [← vec_neg, neg_zero]
    have hb' := (norm_neg b).trans_le hb
    have := (T hb').le_peak (τ := τ) (K := 2 * C * (w / k * ν)) (T hb) p fun r => by
      have h := (H (-b) hb' r).1.2
      have : smear c r (bump (round _ w) M (-vec b 0)) 0 = smear c r (bump (round _ w) M (vec b 0)) 0 := by
        simp only [smear, bump_neg β.even]
        simpa [← vec_neg] using
          (integral_gauss_smul (blur_nonneg c r) (f := fun v => bump (round _ w) M (vec b 0) (vec v 0)) (by fun_prop) (-1)).symm
      simp only [e, mass_bump_neg β, this, gap_eq, map_sub] at h ⊢
      linarith [(H b hb r).1.1]
    have late := c.tailPart_nonneg (integral_bump_sub (round _ w) M (-vec b 0) (vec b 0)) (by simp [Chain.mirror_of_neg (bump_neg β.even)])
    simp only [gap_eq, map_sub c.late, bump_add, c.tailPart_translate_of_mem_core (B.mem_core t), e] at this late ⊢
    linarith
  · have := (hasTotal_single p hw τ).le_peak (τ := τ) (K := 2 * C * (w / k * ν)) (T hb) p fun r => by
      obtain ⟨⟨h, -⟩, h'⟩ := H b hb r
      have h₁ := mul_nonneg (sub_nonneg.2 (lack_le_one ((r - τ) / c.z))) (mass_gap_nonneg (c := c) β 1 M r (vec b 0))
      have h₂ := mul_le_mul_of_nonneg_left (B.zero_le_mass (M := M) β r) (lack_nonneg ((r - τ) / c.z))
      rw [gap_eq, map_sub] at h₁ ⊢
      linarith
    linarith [tailPart_gap_nonneg (c := c) β M (B.atom t + vec b 0)]

variable (n) in
theorem exists_entry_exact : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {d : ℕ} {w ν : ℝ} {a : A}, Sparse c ν → 0 < c.z → 1 ≤ w → 8 * w ≤ d →
    a ≠ 0 → spread c (A.time a) ≤ w → A.Misses (A.time a) (2 * w) 0 → entry c N d w (A.addr a) ≤ single c w (A.time a) + C * (w / d) * (ν * c.z) ∧
    ∀ {τ} u, A.time a ≤ τ → spread c τ ≤ w → A.Misses (τ + c.z) (‖u‖ + 2 * w) 0 → τ - C * c.z ≤ entry c N d w (A.addr a + (u, 0)) ∨
      max (entry c N d w (A.addr a - (u, 0))) (single c w (A.time a)) ≤ entry c N d w (A.addr a + (u, 0)) + C * (w / d) * (ν * c.z) := by
  obtain ⟨C, hC, H⟩ := exists_exact n
  obtain ⟨C', -, H'⟩ := exists_le_G_round n
  refine ⟨max C C', by positivity, fun {c N} A d w ν a S p w1 wd ne sp m => ?_⟩
  have hw : 0 < w := by linarith
  have ν1 := S.one_le
  have hd : d ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < d)).ne'
  have : NeZero d := ⟨hd⟩
  obtain ⟨L⟩ := A.nonempty_lift p
  obtain ⟨h₁, h₂⟩ := H L.toBlurred (t := L.emb a) S w1 wd (mod_cast Nat.le_mul_of_pos_right d (NeZero.pos N.mod)) sp (L.apart m hd) (by simp [L.size_emb ne])
  refine ⟨by grw [entry_le_G hd (L.real_eq a) (L.inCell a), h₁, ← le_max_left], fun {τ} u l sp m => ?_⟩
  obtain ⟨x, e, cell, eq⟩ := exists_entry_eq_G c hd w (A.addr a + (u, 0))
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at e cell
  by_cases h : ‖u‖ ≤ 2 * w ∧ finite (L.atom (L.emb a)) - finite x ∈ lattice (Fin n) (d * N.mod : ℕ)
  · right
    grw [entry_le_G (u := L.atom (L.emb a) + vec (-u) 0) hd (by simp [L.real_eq, sub_eq_add_neg]) (by simpa using L.inCell a), h₂ u h.1, eq,
      gap_eq, gap_eq, bump_congr (u := _ + _) (u' := x) (by simp [L.real_eq, e]) (by simpa using h.2), ← le_max_left]
  left
  grw [eq, ← le_max_right]
  refine H' L.toBlurred hw sp ((L.apart (m.mono (by linarith) (by simp)) hd).one hw (by linarith)) fun t mem => or_iff_not_imp_right.2 fun near => ?_
  obtain ⟨a', rfl⟩ := L.surj (inCell_of_sub cell mem).mem
  rw [L.real_eq, e, one_mul, not_le, ← sub_sub] at near
  have ne' : a' - a ≠ 0 := sub_ne_zero.2 fun z => h ⟨by simpa [z] using near.le, z ▸ mem⟩
  have late := m _ ne' ⟨by simp [(L.inCell a').unique (inCell_of_sub cell mem)], by
    simp only [map_sub, Prod.fst_sub, Prod.fst_zero, sub_zero]
    linarith [norm_le_insert' ((A.addr a').1 - (A.addr a).1) u]⟩
  have := L.size_sub_le τ (L.emb a') (L.emb a)
  grw [← map_sub, L.size_emb ne', L.size_emb ne, l, ← late, add_sub_cancel_left, div_self p.ne', sub_self, zero_div, exp_zero] at this
  linarith [exp_one_gt_d9]

end Grand.Entry
