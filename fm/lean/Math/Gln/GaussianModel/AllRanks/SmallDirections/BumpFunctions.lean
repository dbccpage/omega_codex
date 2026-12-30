import Gln.GaussianModel.AllRanks.SmallDirections.IntegralBasis

noncomputable section

namespace Grand.Scalar

open Real Finset
open scoped BigOperators

variable (n m : ℕ) (X : ℝ)

abbrev Walk := (Fin m → Fin n → ℤ) × (Fin n → ℤ)

def walks : Finset (Walk n m) := (Fintype.piFinset fun _ => cube n X) ×ˢ cube n X

variable {n} {k : ℕ} {F : Type} [Field F] [NumberField F] (H : IntegralBasisVectors n k F)

def reach : ℝ := 2 * ((n + 1) * (k * (H.bound * (m + 1))) + 1)

variable {m}

def bump (i : Fin k) (u : Walk n m) : Fin n → ℤ := ⌊reach m H * X⌋ • H.vec i + (∑ s, u.1 s + u.2)

variable (m) in
structure Spanning (Λ : AddSubgroup (Fin n → ℤ)) : Prop where
  op (i j) : ∀ t ∈ Λ, H.op i j t ∈ Λ
  meets (i) : ∃ u ∈ walks n m X, bump X H i u ∈ Λ

variable {X H} {Λ : AddSubgroup (Fin n → ℤ)} {u : Walk n m}

variable (m H) in
theorem reach_pos : 0 < reach m H := by have := H.one_le_bound; unfold reach; positivity

theorem walk_le (h : u ∈ walks n m X) (j) : |((∑ s, u.1 s + u.2) j : ℝ)| ≤ (m + 1) * X := by
  simp only [walks, mem_product, Fintype.mem_piFinset, mem_cube_iff] at h
  simp only [Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
  grw [abs_add_le, abs_sum_le_sum_abs, sum_le_sum fun s _ => h.1 s j, h.2 j]; simp [add_mul]

variable (x : 1 ≤ X)
include x

theorem walks_nonempty : (walks n m X).Nonempty :=
  have := cube_nonempty (n := n) (zero_le_one.trans x)
  .product (Fintype.piFinset_nonempty.2 fun _ => this) this

theorem norm_walk_le (h : u ∈ walks n m X) : ‖∑ s, u.1 s + u.2‖ ≤ (m + 1) * X := (pi_norm_le_iff_of_nonneg (by positivity)).2 (walk_le h)

variable (m H) in
theorem le_reach : (n + 1) * (k * (H.bound * ((m + 1) * X))) + X ≤ ⌊reach m H * X⌋ := by
  have := Int.lt_floor_add_one (reach m H * X)
  have := H.one_le_bound
  have : 0 ≤ (n + 1) * (k * (H.bound * ((m + 1) * X))) := by positivity
  unfold reach at *; linarith

theorem norm_bump_le (i) (h : u ∈ walks n m X) : ‖bump X H i u‖ ≤ (reach m H * H.bound + (m + 1)) * X := by
  have := reach_pos m H
  have := H.one_le_bound
  grw [bump, norm_add_le, norm_walk_le x h, norm_zsmul_le, H.norm_vec, Int.norm_eq_abs, abs_of_nonneg (by positivity), Int.floor_le]; linarith

theorem le_norm_bump {σ : F →+* ℂ} {z i} (top : ∀ j, ‖H.form σ z (H.vec j)‖ ≤ ‖H.form σ z (H.vec i)‖) (h : u ∈ walks n m X) :
    X * ‖H.form σ z (H.vec i)‖ ≤ ‖H.form σ z (bump X H i u)‖ := by
  have := H.one_le_bound
  grw [bump, map_add, ← norm_sub_le_norm_add, H.norm_form_le top (_ + _), norm_walk_le x h, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast,
    ← le_abs_self, ← le_reach m H x]
  linarith [show 0 ≤ n * (k * (H.bound * ((m + 1) * X))) * ‖H.form σ z (H.vec i)‖ by positivity]

theorem bump_ne_zero (i) (h : u ∈ walks n m X) : bump X H i u ≠ 0 := fun e => by
  have := le_norm_bump (H := H) x (σ := Classical.arbitrary _) (z := 1) (i := i) (by simp [H.form_vec]) h
  simp [e, H.form_vec] at this; nlinarith [H.one_le_den]

theorem card_fibre_le {G : Type} [AddCommGroup G] [DecidableEq G] (f : (Fin n → ℤ) →+ G) {i} (h : f (Pi.single i 1) ≠ 0) (c) :
    3 * #{t ∈ cube n X | f t = c} ≤ 2 * #(cube n X) := by
  have o : 1 ≤ ⌊X⌋ := Int.le_floor.2 (by simpa)
  have : {t ∈ cube n X | f t = c} ⊆ {t ∈ cube n X | ¬f t = c}.image (· + Pi.single i 1) ∪ {t ∈ cube n X | ¬f t = c}.image (· - Pi.single i 1) := fun t a => by
    simp only [mem_union, mem_image, mem_filter, cube, Fintype.mem_piFinset, mem_Icc] at a ⊢
    refine (le_total 0 (t i)).imp (fun l => ⟨t - Pi.single i 1, ⟨fun j => ?_, by simpa [a.2]⟩, by simp⟩) fun l => ⟨t + Pi.single i 1, ⟨fun j => ?_, by simpa [a.2]⟩, by simp⟩
    all_goals have := a.1 j; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]; grind
  have := (card_le_card this).trans ((card_union_le ..).trans (add_le_add card_image_le card_image_le))
  have := card_filter_add_card_filter_not (s := cube n X) (f · = c)
  omega

theorem Spanning.exists_axis (h : Spanning m X H Λ) (j) : ∃ (L : ℤ) (e : Fin n → ℤ), Pi.single j L + e ∈ Λ ∧ ∑ j, |e j| < L ∧ L ≤ ⌊reach m H * H.bound * X⌋ := by
  choose u a b using h.meets
  have := H.one_le_bound
  have := reach_pos m H
  refine ⟨⌊reach m H * X⌋ * H.den, ∑ i, H.op i j (∑ s, (u i).1 s + (u i).2), ?_, ?_, Int.le_floor.2 (by push_cast; grw [H.den_le, Int.floor_le]; linarith)⟩
  · convert Λ.sum_mem (t := univ) fun i _ => h.op i j _ (b i) using 1
    simp only [bump, map_add _ (_ • _), map_zsmul, sum_add_distrib, ← smul_sum, H.sum_op, ← Pi.single_smul']; simp
  have l : ‖∑ i, H.op i j (∑ s, (u i).1 s + (u i).2)‖ ≤ k * (H.bound * ((m + 1) * X)) :=
    (norm_sum_le_of_le (n := fun _ => H.bound * ((m + 1) * X)) _ fun i _ => by grw [H.norm_op, norm_walk_le x (a i)]).trans_eq (by simp)
  generalize ∑ i, H.op i j _ = e at l
  have s := sum_le_card_nsmul univ _ _ fun j _ => (norm_le_pi_norm e j).trans l
  simp only [Int.norm_eq_abs, card_fin, nsmul_eq_mul] at s
  rify; grw [← H.one_le_den]
  linarith [le_reach m H x, show 0 ≤ k * (H.bound * ((m + 1) * X)) by positivity]

theorem Spanning.reduce (h : Spanning m X H Λ) (q : (Fin n → ℤ) ⧸ Λ) : ∃ z ∈ cube n (reach m H * H.bound * X), ↑z = q := by
  obtain ⟨z, rfl : ↑z = q, least⟩ := (InvImage.wf (fun z : Fin n → ℤ => ∑ j, (z j).natAbs) wellFounded_lt).has_min {z | ↑z = q} q.exists_rep
  refine ⟨z, Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (not_lt.1 fun l => ?_)), rfl⟩
  obtain ⟨L, e, b, d, le⟩ := h.exists_axis x i
  refine least (z - (if 0 ≤ z i then 1 else -1 : ℤ) • (Pi.single i L + e)) (QuotientAddGroup.eq.2 (by simpa only [neg_sub, sub_add_cancel] using Λ.zsmul_mem b _)) ?_
  have c (j) : |(z - (if 0 ≤ z i then 1 else -1 : ℤ) • (Pi.single i L + e) : Fin n → ℤ) j| ≤ |z j| - (if j = i then L else 0) + |e j| := by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
    have := le.trans_lt l
    have := (sum_nonneg fun j _ => abs_nonneg (e j)).trans_lt d
    clear least; split_ifs <;> grind
  change _ < _; zify; grw [sum_le_sum fun j _ => c j]; simp [sum_add_distrib]; omega

open Classical in
theorem Spanning.index_mul_le (h : Spanning m X H Λ) : Λ.index ≠ 0 ∧ ∀ c, Λ.index * #{t ∈ cube n X | c + t ∈ Λ} ≤ #(cube n (reach m H * H.bound * X + X)) := by
  choose z a b using h.reduce x
  have : Fintype ((Fin n → ℤ) ⧸ Λ) := .ofSurjective (fun t : cube n (reach m H * H.bound * X) => t.1) fun q => ⟨⟨_, a q⟩, b q⟩
  refine ⟨Λ.index_ne_zero_of_finite, fun c => ?_⟩
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun q => z q.1 + q.2) (fun q e => mem_cube_iff.2 fun i => ?_) fun q e q' e' (k : _ + _ = _ + _) => ?_
  · simpa using (abs_add_le ..).trans (add_le_add (mem_cube_iff.1 (a q.1) i) (mem_cube_iff.1 (mem_filter.1 (mem_product.1 e).2).1 i))
  have : q.1 = q'.1 := by
    rw [← b q.1, ← b q'.1, QuotientAddGroup.eq]
    convert sub_mem (mem_filter.1 (mem_product.1 e).2).2 (mem_filter.1 (mem_product.1 e').2).2 using 1; linear_combination -k
  exact Prod.ext this (by simpa [this] using k)

omit x

open Classical in
variable (m H) in
theorem exists_share_le : ∃ A ≥ (1 : ℝ), ∀ X ≥ 1, ∀ Λ : AddSubgroup (Fin n → ℤ), Spanning m X H Λ → ∀ d, d ∣ Λ.index →
    d ≤ A * X ^ n ∧ ∀ i, 𝔼 u ∈ walks n m X, (if bump X H i u ∈ Λ then 1 else 0) ≤ A / d := by
  have r := mul_pos (reach_pos m H) (one_pos.trans_le H.one_le_bound)
  refine ⟨(2 * (2 * (reach m H * H.bound) + 3)) ^ n, one_le_pow₀ (by linarith), fun X x Λ h d dv => ?_⟩
  obtain ⟨z, l⟩ := h.index_mul_le x
  have p : 0 ≤ X := by linarith
  replace l (c) : (d : ℝ) * #{t ∈ cube n X | c + t ∈ Λ} ≤ ((2 * (reach m H * H.bound) + 3) * X) ^ n := by
    grw [Nat.le_of_dvd z.bot_lt dv, ← Nat.cast_mul, l c, card_cube_le (by positivity)]; gcongr 1; linarith
  refine ⟨?_, fun i => ?_⟩
  · refine ((le_mul_of_one_le_right d.cast_nonneg (Nat.one_le_cast.2 (card_pos.2 ⟨0, by simpa [mem_cube p]⟩))).trans (l 0)).trans ?_
    rw [← mul_pow]; gcongr 2; linarith
  rw [walks, expect_product]
  refine expect_le (walks_nonempty x).fst fun u _ => ?_
  rw [expect_eq_sum_div_card, sum_boole, div_le_div_iff₀ (mod_cast (cube_nonempty p).card_pos) (mod_cast Nat.pos_of_dvd_of_pos dv z.bot_lt), mul_comm]
  simp only [bump, ← add_assoc]
  grw [l, ← le_card_cube p, ← mul_pow]; gcongr 1; nlinarith

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (ultra : IsNonarchimedean v)

def openBall {c : ℝ} (p : 0 < c) : AddSubgroup K where
  carrier := {x | v x < c}
  add_mem' a b := (ultra ..).trans_lt (max_lt a b)
  zero_mem' := by simpa
  neg_mem' := by simp

@[simp] theorem mem_openBall {c} (p : 0 < c) {x} : x ∈ openBall ultra p ↔ v x < c := .rfl

theorem pow_dvd_of_abv {p : ℕ} (prime : ∀ m : ℤ, v m < 1 ↔ (p : ℤ) ∣ m) (k) : ∀ {d : ℕ}, v d < v p ^ k → p ^ (k + 1) ∣ d := by
  have a {d : ℕ} : v d < 1 ↔ p ∣ d := by simpa [Int.natCast_dvd_natCast] using prime d
  induction k with
  | zero => simp [a]
  | succ k h =>
    intro d l
    obtain ⟨d, rfl⟩ := a.1 (l.trans_le (pow_le_one₀ (by simp) (a.2 dvd_rfl).le))
    rw [Nat.cast_mul, map_mul] at l; rw [pow_succ'] at l ⊢
    exact mul_dvd_mul_left p (h (lt_of_mul_lt_mul_left l (by simp)))

variable (m H) in
theorem exists_best_bump [NeZero k] : ∃ A ≥ (1 : ℝ), ∀ X ≥ 1, ∀ {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ} (ultra : IsNonarchimedean v) {p : ℕ}, p.Prime →
    (∀ m : ℤ, v m < 1 ↔ (p : ℤ) ∣ m) → ∀ α : (Fin n → ℤ) →+ K, (∀ i j t, v (α (H.op i j t)) ≤ v (α t)) → (∀ i, ∀ u ∈ walks n m X, α (bump X H i u) ≠ 0) →
    ∀ j ρ (z : 0 < ρ), ρ ≤ v (α (Pi.single j 1)) →
    ∀ d, p ≤ d → d ∣ ((openBall ultra z).comap α).index → ∃ i, 𝔼 u ∈ walks n m X, log (max (v (α (bump X H i u))) ρ) ≤
      𝔼 u ∈ walks n m X, log (v (α (bump X H i u))) + (if p ≤ A * X ^ n then -log (v p) else 0) * A * (1 / d + 2 / p ^ 2) := by
  classical
  obtain ⟨A, one, share⟩ := exists_share_le m H
  refine ⟨A, one, fun X x K _ _ v ultra p prime dvd α op ne j ρ z l d pd dv => ?_⟩
  choose low mem least using fun i => exists_min_image _ (fun u => v (α (bump X H i u))) (walks_nonempty (m := m) x)
  obtain ⟨i, -, best⟩ := exists_max_image univ (fun i => v (α (bump X H i (low i)))) univ_nonempty
  have q : 0 < v p := v.pos (mod_cast prime.ne_zero)
  have q' : v p < 1 := by simpa using dvd p
  have lq := neg_pos.2 (log_neg q q')
  have two : (2 : ℝ) ≤ p := mod_cast prime.two_le
  set B := (if p ≤ A * X ^ n then -log (v p) else 0) * A with eB
  have pB : 0 ≤ B := by positivity
  let g (c) := 𝔼 u ∈ walks n m X, log (max (v (α (bump X H i u))) c)
  have step {c c'} (z : 0 < c) (l : v p * c ≤ c') {d} (pd : p ≤ d) (dv : d ∣ ((openBall ultra z).comap α).index) : g c ≤ g c' + B / d := by
    have : g c ≤ g c' + -log (v p) * 𝔼 u ∈ walks n m X, if bump X H i u ∈ (openBall ultra z).comap α then 1 else 0 := by
      rw [mul_expect, ← expect_add_distrib]
      refine expect_le_expect fun u a => ?_
      split_ifs with h
      · rw [max_eq_right (le_of_lt h)]; linarith [log_mul q.ne' z.ne', log_le_log (by positivity) (le_max_of_le_right (b := v (α (bump X H i u))) l)]
      · rw [max_eq_left (not_lt.1 h), mul_zero, add_zero]; exact log_le_log (v.pos (ne i u a)) (le_max_left ..)
    refine this.trans (add_le_add le_rfl ?_)
    by_cases! h : ∃ u ∈ walks n m X, bump X H i u ∈ (openBall ultra z).comap α
    · obtain ⟨u, a, b⟩ := h
      obtain ⟨s, t⟩ := share X x ((openBall ultra z).comap α)
        ⟨fun i j t => (op i j t).trans_lt, fun k => ⟨_, mem k, ((best k (mem_univ k)).trans (least i u a)).trans_lt b⟩⟩ d dv
      rw [eB, ite_eq_left (le_trans (mod_cast pd) s), mul_div_assoc]; gcongr; convert t i
    · rw [expect_eq_zero fun u a => ite_eq_right (h u a), mul_zero]; positivity
  set w := v (α (Pi.single j 1))
  have pw : 0 < w := z.trans_le l
  have chain (k : ℕ) : g ρ + 2 * (B / p ^ (k + 2)) ≤ g (v p ^ (k + 1) * w) + B * (1 / d + 2 / p ^ 2) := by
    induction k with
    | zero => linear_combination step (c' := v p ^ (0 + 1) * w) z (by simpa [q]) pd dv
    | succ k h =>
      have z : 0 < v p ^ (k + 1) * w := by positivity
      have a := step (c' := v p ^ (k + 1 + 1) * w) z (le_of_eq (by ring)) (d := p ^ (k + 2)) (Nat.le_self_pow (by simp) p) (pow_dvd_of_abv dvd _
        (lt_of_mul_lt_mul_right (by simpa only [AddSubgroup.mem_comap, map_nsmul, mem_openBall, nsmul_eq_mul _ (α _), map_mul] using
          ((openBall ultra z).comap α).nsmul_index_mem (Pi.single j 1)) pw.le))
      have b : B / p ^ (k + 1 + 2) ≤ B / p ^ (k + 2) / 2 := by rw [pow_succ _ (k + 2), div_div]; gcongr
      push_cast at a; linarith
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (div_pos (v.pos (ne i _ (mem i))) pw) q'
  refine ⟨i, (le_of_add_le_of_nonneg_left (chain k) (by positivity)).trans_eq (congrArg (· + _) (expect_congr rfl fun u a => ?_))⟩
  rw [max_eq_left]; grw [← least i u a, ← (lt_div_iff₀ pw).1 small, pow_le_pow_of_le_one q.le q'.le k.le_succ]

end Grand.Scalar
