import Gln.GaussianModel.AllRanks.SmallDirections.BumpFunctions
import Gln.GaussianModel.AllRanks.SmallDirections.Halasz
import Gln.GaussianModel.AllRanks.SmallDirections.FejerSieve

noncomputable section

namespace Grand.Scalar

open Real Finset
open ZMod (stdAddChar)
open scoped BigOperators

variable {n m k : ℕ} {X : ℝ} {F : Type} [Field F] [NumberField F] (H : IntegralBasisVectors n k F)

theorem exists_mixing : ∃ m, ∀ X ≥ (1 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (f : (Fin n → ℤ) →+ ZMod p) (j), f (Pi.single j 1) ≠ 0 → ∀ (c : ZMod p) i,
    𝔼 u ∈ walks n m X, hit (c + f (bump X H i u)) ≤ 1 / 8 * ((∑ j ∈ {(0 : ZMod p)}ᶜ, ‖𝔼 t ∈ cube n X, stdAddChar (j * f t)‖ ^ 2) / p) := by
  obtain ⟨m, h⟩ := halasz_character_sum_le (ε := 1 / 8) (by simp)
  refine ⟨m, fun X x p _ f j ne c i => ?_⟩
  grw [← mul_div_assoc, ← h p _ f (cube_nonempty (by linarith)) (card_fibre_le x f ne)]
  simp only [hit_eq_sum_re_stdAddChar_div, ← expect_div, expect_sum_comm, ← Complex.re_expect]
  gcongr with j
  have e (t : Finset (Fin m)) (u : Fin m → ZMod p) : stdAddChar (∑ s ∈ t, u s) = ∏ s ∈ t, stdAddChar (u s) := by
    induction t using cons_induction with | empty => simp | cons _ _ _ h => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, h]
  simp only [walks, expect_product, bump, map_add, map_sum, mul_add, mul_sum, AddChar.map_add_eq_mul, e, ← mul_expect, ← expect_mul]
  grw [← expect_pow (cube n X) fun t => stdAddChar (j * f t), Complex.re_le_norm]; simp [pow_succ]

section

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (ultra : IsNonarchimedean v) {p : ℕ} (dvd : ∀ m : ℤ, v m < 1 ↔ (p : ℤ) ∣ m)
include ultra

theorem abv_int_mul_le (k : ℤ) (x : K) : v (k * x) ≤ v x := by
  rw [map_mul]; exact mul_le_of_le_one_left (by simp) (ultra.apply_intCast_le_one (by simp) (by simp) (by simp))

theorem abv_sub_le {x y : K} {c : ℝ} (a : v x ≤ c) (b : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]; exact (ultra ..).trans (by simp [a, b])

include dvd

theorem exists_res {ϖ : K} {ρ : ℝ} (lo : v p * v ϖ ≤ ρ) (hi : ρ ≤ v ϖ) : ∃ (G : AddSubgroup K) (res : K → ZMod p), (∀ x, (∃ k : ℤ, v (x - k * ϖ) ≤ ρ) → x ∈ G) ∧
    (∀ x ∈ G, ∀ y ∈ G, res (x - y) = res x - res y) ∧ ∀ x ∈ G, max (v x) ρ = if res x = 0 then ρ else v ϖ := by
  let G : AddSubgroup K := .ofSub {x | ∃ k : ℤ, v (x - k * ϖ) ≤ ρ} ⟨0, 0, by simpa using le_trans (by positivity) lo⟩
    fun x ⟨k, a⟩ y ⟨l, b⟩ => ⟨k - l, by convert abv_sub_le ultra a b using 2; push_cast; ring⟩
  choose! k near using fun x (h : x ∈ G) => h
  have le {x} (a : x ∈ G) (b : v (k x * ϖ) ≤ ρ) : v x ≤ ρ := by simpa using (ultra ..).trans (max_le (near x a) b)
  obtain e | hi := hi.eq_or_lt
  · exact ⟨G, 0, fun _ => id, by simp, fun x a => by simpa using le a (e ▸ abv_int_mul_le ultra ..)⟩
  have unit {j : ℤ} (h : (j : ZMod p) ≠ 0) : v (j * ϖ) = v ϖ := (abv_int_mul_le ultra ..).antisymm (by
    rw [map_mul]; exact le_mul_of_one_le_left (by simp) (not_lt.1 (by rwa [dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd])))
  refine ⟨G, (k ·), fun _ => id, fun x a y b => by_contra fun e => hi.not_ge ?_, fun x a => ?_⟩
  · rw [← unit (j := k (x - y) - (k x - k y)) (by simpa [sub_eq_zero] using e)]
    convert abv_sub_le ultra (abv_sub_le ultra (near x a) (near y b)) (near _ (sub_mem a b)) using 2; push_cast; ring
  split_ifs with e
  · obtain ⟨j, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e
    exact max_eq_right (le a (by rw [e]; push_cast; grw [mul_assoc, map_mul, abv_int_mul_le ultra, lo]))
  · have := ultra.add_eq_right_of_lt v.map_neg ((near x a).trans_lt (hi.trans_eq (unit e).symm))
    rw [sub_add_cancel, unit e] at this; simp [this, hi.le]

theorem exists_radius [CharZero K] [NeZero n] (prime : p.Prime) (α : (Fin n → ℤ) →+ K) (inj : Function.Injective α) (O : Finset K) (r : ℝ) :
    ∃ (ϖ : K) (ρ : ℝ) (z : 0 < ρ), v p * v ϖ ≤ ρ ∧ ρ ≤ v ϖ ∧ (ρ ≠ v ϖ → p ≤ r ∧ ∃ j, α (Pi.single j 1) = ϖ) ∧
      (∀ x, (x ∈ O ∨ ∃ j, α (Pi.single j 1) = x) → ∃ k : ℤ, v (x - k * ϖ) ≤ ρ) ∧ ((∃ b ∈ O, ∀ t, ρ ≤ v (b + α t)) ∨
        ∃ j, ρ ≤ v (α (Pi.single j 1)) ∧ ∃ d, (d = p ^ 2 ∨ d = p ∧ r < p) ∧ d ∣ ((openBall ultra z).comap α).index) := by
  classical
  obtain ⟨j, top⟩ := Finite.exists_max fun j => v (α (Pi.single j 1))
  set ϖ := α (Pi.single j 1) with e
  have w : 0 < v ϖ := v.pos (by simp [e, map_eq_zero_iff _ inj])
  have q : 0 < v p := v.pos (mod_cast prime.ne_zero)
  have lo (x) : v p * v x ≤ v x := by simpa using abv_int_mul_le ultra p x
  have all (t) : v (α t) ≤ v ϖ := by
    rw [apply_eq_sum]
    exact sum_induction _ (v · ≤ v ϖ) (fun _ _ a b => (ultra ..).trans (max_le a b)) (by simp) fun i _ => by grw [zsmul_eq_mul, abv_int_mul_le ultra, top]
  by_cases! big : ∃ b ∈ O, v ϖ < v b
  · obtain ⟨c, a, l⟩ := big
    obtain ⟨b, m, best⟩ := O.exists_max_image v ⟨c, a⟩
    replace l := l.trans_le (best c a)
    exact ⟨b, v b, w.trans l, lo b, le_rfl, by simp, fun x h => ⟨0, by simpa using h.elim (best x) fun ⟨i, e⟩ => e ▸ (top i).trans l.le⟩,
      .inl ⟨b, m, fun t => (ultra.add_eq_left_of_lt v.map_neg ((all t).trans_lt l)).ge⟩⟩
  have le (x) (h : x ∈ O ∨ ∃ j, α (Pi.single j 1) = x) : v x ≤ v ϖ := h.elim (big x) fun ⟨i, e⟩ => e ▸ top i
  have pow {ρ} {z : 0 < ρ} {d : ℕ} (h : d • Pi.single j 1 ∈ (openBall ultra z).comap α) (k) (l : ρ ≤ v p ^ k * v ϖ) : p ^ (k + 1) ∣ d := by
    simp only [AddSubgroup.mem_comap, map_nsmul, mem_openBall, nsmul_eq_mul _ (α _), map_mul] at h
    exact pow_dvd_of_abv dvd k (lt_of_mul_lt_mul_right (h.trans_le l) w.le)
  obtain large | small := lt_or_ge r p
  · exact ⟨ϖ, _, w, lo ϖ, le_rfl, by simp, fun x h => ⟨0, by simpa using le x h⟩,
      .inr ⟨j, le_rfl, _, .inr ⟨by simp, large⟩, pow (AddSubgroup.nsmul_index_mem ..) 0 (by simp)⟩⟩
  choose k _ least using fun x => (Ico (0 : ℤ) p).exists_min_image (fun k => v (x - k * ϖ)) (by simp [prime.pos])
  obtain ⟨x, mem, worst⟩ := (O ∪ univ.image fun j => α (Pi.single j 1)).exists_max_image (fun x => v (x - k x * ϖ)) (by simp)
  simp only [mem_union, mem_image, mem_univ, true_and] at mem worst
  obtain deep | deep := le_or_gt (v (x - k x * ϖ)) (v p * v ϖ)
  · exact ⟨ϖ, _, mul_pos q w, le_rfl, lo ϖ, fun _ => ⟨small, j, rfl⟩, fun y h => ⟨_, (worst y h).trans deep⟩,
      .inr ⟨j, lo ϖ, _, .inl rfl, pow (AddSubgroup.nsmul_index_mem ..) 1 (by simp)⟩⟩
  have z := (mul_pos q w).trans deep
  have hi : v (x - k x * ϖ) ≤ v ϖ := (least x 0 (by simp [prime.pos])).trans (by simpa using le x mem)
  refine ⟨ϖ, _, z, deep.le, hi, fun _ => ⟨small, j, rfl⟩, fun y h => ⟨_, worst y h⟩, ?_⟩
  let G := openBall ultra z ⊔ .zmultiples ϖ
  have kill (t) : p • α t ∈ openBall ultra z := by grw [mem_openBall, nsmul_eq_mul, map_mul, all]; exact deep
  have far : x ∉ G := fun h => by
    obtain ⟨y, a, _, ⟨l, rfl⟩, b⟩ := AddSubgroup.mem_sup.1 h
    refine (least x (l % p) (mem_Ico.2 ⟨Int.emod_nonneg _ (mod_cast prime.ne_zero), Int.emod_lt_of_pos _ (mod_cast prime.pos)⟩)).not_gt
      (lt_of_eq_of_lt (congrArg v ?_) (add_mem a (kill ((l / p) • Pi.single j 1))))
    rw [map_zsmul, ← b, Int.emod_def]; simp [e]; ring
  by_cases! h : ∀ t, α t ∈ G
  · exact .inl ⟨x, mem.resolve_right fun ⟨i, e⟩ => far (e ▸ h _), fun t => not_lt.1 fun l => far ((G.add_mem_cancel_right (h t)).1 (AddSubgroup.mem_sup_left l))⟩
  obtain ⟨t, h⟩ := h
  refine .inr ⟨j, hi, _, .inl rfl, ?_⟩
  rw [← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (le_sup_left : _ ≤ G)), pow_succ]
  refine mul_dvd_mul (pow (AddSubgroup.nsmul_relIndex_mem _ (K := G.comap α) (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples ϖ))) 0 (by simpa))
    (by_contra fun c => h ?_)
  obtain ⟨a, b, c⟩ := (prime.coprime_iff_not_dvd.2 c).isCoprime
  have := add_mem (zsmul_mem (show p • t ∈ G.comap α from AddSubgroup.mem_sup_left (by rw [map_nsmul]; exact kill t)) a) (zsmul_mem ((G.comap α).nsmul_index_mem t) b)
  rwa [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, c, one_smul] at this

end

variable (m) in
theorem exists_local_fewResiduesSubgroup [NeZero n] [NeZero k] : ∃ A ≥ (1 : ℝ), ∀ X ≥ (1 : ℝ), ∀ {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}, IsNonarchimedean v → ∀ {p : ℕ}, p.Prime →
    (∀ m : ℤ, v m < 1 ↔ (p : ℤ) ∣ m) → ∀ α : (Fin n → ℤ) →+ K, (∀ i j t, v (α (H.op i j t)) ≤ v (α t)) → Function.Injective α →
    ∀ O : Finset K, ∃ (G : AddSubgroup K) (res : K → ZMod p) (θ c : ℝ),
    (∀ t, α t ∈ G) ∧ (∀ b ∈ O, b ∈ G) ∧ (∀ x ∈ G, ∀ y ∈ G, res (x - y) = res x - res y) ∧ 0 ≤ θ ∧ θ ≤ -log (v p) ∧
    (θ ≠ 0 → p ≤ X ^ n ∧ ∃ j, res (α (Pi.single j 1)) ≠ 0) ∧ (∀ x ∈ G, v x ≤ exp (c - θ * hit (res x))) ∧ ∃ i b, (b = 0 ∨ b ∈ O ∧ i = 0) ∧
      c - θ * 𝔼 u ∈ walks n m X, hit (res (b + α (bump X H i u))) ≤
        𝔼 u ∈ walks n m X, log (v (b + α (bump X H i u))) + (if p ≤ A * X ^ n then -log (v p) else 0) * A * (1 / X ^ n + 3 / p ^ 2) := by
  obtain ⟨A, one, best⟩ := exists_best_bump m H
  refine ⟨A, one, fun X x K _ _ v ultra p prime dvd α op inj O => ?_⟩
  obtain ⟨ϖ, ρ, z, lo, hi, lead, near, alt⟩ := exists_radius ultra dvd prime α inj O (X ^ n)
  obtain ⟨G, res, mem, sub, val⟩ := exists_res ultra dvd lo hi
  have all (t) : α t ∈ G := by rw [apply_eq_sum]; exact sum_mem fun j _ => zsmul_mem (mem _ (near _ (.inr ⟨j, rfl⟩))) _
  have off (b) (h : b ∈ O) := mem b (near b (.inl h))
  have eq (x) (h : x ∈ G) : log (max (v x) ρ) = log (v ϖ) - (log (v ϖ) - log ρ) / p - (log (v ϖ) - log ρ) * hit (res x) := by
    rw [val x h, hit]; split_ifs <;> ring
  have q : 0 < v p := v.pos (mod_cast prime.ne_zero)
  have lq := neg_pos.2 (log_neg q (by simpa using dvd p))
  have w := z.trans_le hi
  refine ⟨G, res, _, _, all, off, sub, sub_nonneg.2 (log_le_log z hi), by linarith [log_le_log (mul_pos q w) lo, log_mul q.ne' w.ne'], fun h => ?_,
    fun x h => (le_max_left _ ρ).trans ((le_exp_log _).trans_eq (congrArg exp (eq x h))), ?_⟩
  · obtain ⟨a, j, rfl⟩ := lead fun e => h (by simp [e])
    exact ⟨a, j, fun e => h (by have := val _ (all (Pi.single j 1)); simp only [max_eq_left hi, e, ↓reduceIte] at this; simp [this])⟩
  have mean {b} (h : b ∈ G) (i) := expect_congr (s := walks n m X) rfl fun u _ => eq _ (add_mem h (all (bump X H i u)))
  simp only [expect_sub_distrib _ (fun _ => _ - _), expect_const (walks_nonempty x), ← mul_expect] at mean
  obtain ⟨b, a, far⟩ | ⟨j, l, d, size, dv⟩ := alt
  · refine ⟨0, b, .inr ⟨a, rfl⟩, ?_⟩
    rw [← mean (off b a)]; simp only [max_eq_left (far _), le_add_iff_nonneg_right]; positivity
  obtain ⟨i, h⟩ := best X x ultra prime dvd α op (fun i u h => (map_ne_zero_iff _ inj).2 (bump_ne_zero x i h)) j ρ z l d
    (by rcases size with rfl | ⟨rfl, -⟩; exacts [Nat.le_self_pow two_ne_zero p, le_rfl]) dv
  refine ⟨i, 0, .inl rfl, ?_⟩
  rw [← mean (zero_mem G)]; simp only [zero_add]; grw [h]; gcongr _ + _ * ?_
  obtain rfl | ⟨rfl, l⟩ := size
  · have : 0 ≤ 1 / X ^ n := by positivity
    push_cast; linear_combination this
  · gcongr; norm_num

end Grand.Scalar
