import Gln.GaussianModel.AllRanks.Toric.MonomialModules

noncomputable section

namespace Grand.Toric

open Finset GaussianFoundations Filter Topology

variable {E : Type} [AddCommGroup E] {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {P Q R Z : Val E → ℝ} {X : α}

theorem le_of_corners {F : (ι → ℕ) → ℝ} {T a : ι → ℕ}
    (convex : ∀ c i, c + Pi.single i 1 + Pi.single i 1 ≤ T → 2 * F (c + Pi.single i 1) ≤ F c + F (c + Pi.single i 1 + Pi.single i 1))
    (corner : ∀ c ≤ T, (∀ i, c i ≠ 0 → c i = T i) → F c ≤ 0) (l : a ≤ T) : F a ≤ 0 := by
  obtain ⟨c, m, h⟩ := exists_max_image (Iic T) (fun c => toLex (F c, ∑ i, c i)) nonempty_Iic
  simp only [mem_Iic, Prod.Lex.toLex_le_toLex'] at m h
  refine (h a l).1.trans (corner c m fun i n => by_contra fun t => ?_)
  have l : c + Pi.single i 1 ≤ T := fun j => by have := m j; by_cases e : j = i <;> simp_all; omega
  obtain ⟨b, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ c from fun j => by by_cases e : j = i <;> simp [e]; omega)
  simpa [sum_add_distrib] using (h _ l).2 (by linarith [convex b i l, (h _ l).1, (h b (le_self_add.trans m)).1])

@[fun_prop] theorem isPolytope_neg_lin (φ : E) : IsPolytope (-lin φ) := isPolytope_neg_unit φ

namespace Monomials

variable (M : Monomials E α d) (χ : ι → E)

def erosion (P : Val E → ℝ) (b : ι → ℕ) : α := (Iic b).inf' nonempty_Iic fun k => M.Γ (P - lin (pt χ k))

theorem le_erosion {b} : X ≤ M.erosion χ P b ↔ ∀ k ≤ b, X ≤ M.Γ (P - lin (pt χ k)) := by simp [erosion]

theorem erosion_le (b) : M.erosion χ P b ≤ M.Γ P := by simpa using (M.le_erosion χ).1 le_rfl 0 zero_le

theorem sec_erosion (p : IsPolytope P) (b) : M.Sec (P - box χ b) (M.erosion χ P b) := by
  classical
  refine ⟨(Iic b).image fun k => P - lin (pt χ k), forall_mem_image.2 fun k m => ⟨by fun_prop, inf'_le _ m⟩, fun G =>
    exists_mem_image.2 ⟨fun i => if 0 ≤ G (χ i) then b i else 0, mem_Iic.2 fun i => by dsimp; split_ifs <;> omega, ?_⟩⟩
  simp only [Pi.sub_apply, lin_apply, apply_pt, box_apply]
  gcongr _ - ∑ i, ?_ with i
  split_ifs with h; exacts [by simp [seg, h], by simp [seg, le_of_not_ge h]]

theorem erosion_succ (p : IsPolytope P) (b i) : M.erosion χ P (b + Pi.single i 1) = M.erosion χ P b ⊓ M.act (-χ i) (M.erosion χ P b) := by
  refine eq_of_forall_le_iff fun X => ?_
  have e k : P - lin (pt χ k) + lin (-χ i) = P - lin (pt χ (k + Pi.single i 1)) := by simp; ring
  simp only [erosion, map_finset_inf', le_inf_iff, le_inf'_iff, mem_Iic, Function.comp, M.act_eq _ (p.sub_lin _), e]
  refine ⟨fun h => ⟨fun k l => h k (l.trans le_self_add), fun k l => h _ (by gcongr)⟩, fun h k l => ?_⟩
  by_cases z : k i = 0
  · exact h.1 k fun j => by by_cases e : j = i; exacts [by simp [e, z], by simpa [e] using l j]
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ k from fun j => by by_cases e : j = i <;> simp [e]; omega)
    exact h.2 k (le_of_add_le_add_right l)

theorem erosion_convex (p : IsPolytope P) (b i) :
    2 * rk (M.erosion χ P (b + Pi.single i 1)) ≤ rk (M.erosion χ P b) + rk (M.erosion χ P (b + Pi.single i 1 + Pi.single i 1)) := by
  have ⟨u, v⟩ := le_inf_iff.1 (M.erosion_succ χ p b i).le
  have := rk_mono (sup_le v ((M.act _).monotone u))
  grw [M.erosion_succ χ p (b + _), ← M.rk_act (-χ i) (M.erosion χ P b), ← this, rk_sup_add_inf, M.rk_act, two_mul]

variable [Module ℚ E] {M χ} {s : Finset ι} {c : ι → ℕ} {n : ℕ}

omit [DecidableEq ι] in
theorem Sec.eq_bot (h : M.Sec (box χ c - box χ 1) X) (l : X ≤ M.Γ (box χ (2 ^ n • 1))) (z : ∀ i ∉ s, c i = 0) (few : #s < d) : X = ⊥ := by
  refine by_contra fun ne => ne (rk_eq_zero.1 ((rk_nonneg _).antisymm' ?_))
  grw [l, map_nsmul, M.rk_pow (by simp), h.rk_le ne (by simp) (by simp), M.rk_box_eq_zero χ z few, mul_zero]

theorem Sec.rk_le_box (h : M.Sec (box χ c - box χ 1) X) {b : ι → ℕ} (l : X ≤ M.Γ (box χ b)) (z : ∀ i ∉ s, c i = 0) (e : #s = d) :
    rk X ≤ rk (M.Γ (box χ c)) := by
  classical
  let p (r : ℝ) (c) := ∃ Y, M.Sec (box χ c - box χ 1) Y ∧ Y ≤ M.Γ (box χ b + box χ c) ∧ rk Y = r
  have step r c (z : ∀ i ∉ s, c i = 0) i (m : i ∈ s) : p r c → p (2 * r) (c + Pi.single i (c i)) := by
    rintro ⟨Y, y, l, rfl⟩
    have e : box χ (c + Pi.single i (c i)) = box χ c + seg (c i • χ i) := by rw [map_add, box_single, seg_nsmul]
    have f : box χ c = box χ (Function.update c i 0) + seg (c i • χ i) := by
      rw [seg_nsmul, ← box_single, ← map_add]; congr; ext j; by_cases e : j = i <;> simp [e]
    generalize c i • χ i = φ at e f
    refine ⟨Y ⊔ M.act φ Y, ?_, ?_, ?_⟩
    · obtain ⟨t, u, v⟩ := y
      refine ⟨t.image (· + seg φ), forall_mem_image.2 fun P m => ?_, fun G => exists_mem_image.2 ((v G).imp fun P h => ⟨h.1, ?_⟩)⟩
      · obtain ⟨p, l⟩ := u P m
        exact ⟨by fun_prop, by grw [l, M.act_eq _ p]; exact sup_le (M.mono (by simp [seg_nonneg])) (M.mono (by simp [lin_le_seg]))⟩
      · simpa [e, add_sub_right_comm] using h.2
    · grw [l, M.act_eq _ (by fun_prop), e, ← add_assoc]
      exact sup_le (M.mono (by simp [seg_nonneg])) (M.mono (by simp [lin_le_seg]))
    · have := ((y.inf (y.act φ) (A := box χ (Function.update c i 0) - box χ 1 + lin φ) fun G => ?_).act (-φ))
      · rw [map_neg, add_neg_cancel_right] at this
        obtain ⟨n, k⟩ := Finite.exists_le (b + c)
        have := congrArg rk (this.eq_bot (n := n) (s := s.erase i) ?_ (fun j => by by_cases e : j = i <;> simp +contextual [e, z]) (‹#s = d› ▸ card_erase_lt_of_mem m))
        · rw [M.rk_act, rk_bot] at this
          linarith [rk_sup_add_inf Y (M.act φ Y), M.rk_act φ Y]
        grw [inf_le_right, l, M.act_eq _ (by fun_prop), M.act_eq _ (by fun_prop), map_neg, add_neg_cancel_right, ← map_add]
        exact M.mono (box_mono χ fun j => (k j).trans (by simpa using n.lt_two_pow_self.le))
      rcases le_total (G φ) 0 with h | h <;> simp [f, seg, h, add_sub_right_comm]
  have key (n : ℕ) : p ((2 ^ n) ^ d * rk X) (2 ^ n • c) := by
    induction n with
    | zero => simpa using ⟨X, h, l.trans (M.mono (by simp [box_nonneg])), rfl⟩
    | succ n ih =>
      convert double_induction (s := s) (p := fun k => p (2 ^ k * ((2 ^ n) ^ d * rk X))) (c := 2 ^ n • c) (by simpa) (by simpa using ih)
        (fun k c z i m h => by rw [pow_succ', mul_assoc]; exact step _ c z i m h) using 1
      · rw [e]; ring
      · rw [pow_succ', mul_smul]
  refine M.le_rk (by simp) (isPolytope_box χ b) fun n => ?_
  obtain ⟨Y, -, l, e⟩ := key n
  grw [← e, l, map_nsmul]

variable (M χ)

theorem rk_le_of_erosion {a m : ι → ℕ} (h : ∀ b ≥ m, X ≤ M.erosion χ (box χ (a + b)) b) : rk X ≤ rk (M.Γ (box χ (a + 1))) := by
  let f (c : ι → ℕ) : ℝ := ∑ J ∈ powersetCard (d + 1) univ, ∏ j ∈ J, (c j : ℝ)
  have affine (c : ι → ℕ) i : 2 * f (c + Pi.single i 1) = f c + f (c + Pi.single i 1 + Pi.single i 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    have e (J : Finset ι) (n : i ∉ J) (c : ι → ℕ) : ∏ j ∈ J, ((c + Pi.single i 1 : ι → ℕ) j : ℝ) = ∏ j ∈ J, (c j : ℝ) :=
      prod_congr rfl fun j m => by simp [ne_of_mem_of_not_mem m n]
    by_cases m : i ∈ J
    · simp only [← mul_prod_erase J _ m, e _ (notMem_erase i J)]; simp; ring
    · simp only [e J m, two_mul]
  have lim := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (rk (M.Γ (box χ 1)))).mul_const (f (a + 1))
  rw [zero_mul] at lim
  obtain ⟨N, big⟩ := Finite.exists_le (a + 1 + m)
  refine sub_nonpos.1 (ge_of_tendsto lim ((eventually_ge_atTop N).mono fun n l => ?_))
  have big : a + 1 + m ≤ 2 ^ n • 1 := fun i => (big i).trans (l.trans (by simpa using n.lt_two_pow_self.le))
  obtain ⟨b, T⟩ := le_iff_exists_add.1 (le_self_add.trans big)
  have p := isPolytope_box χ (a + b)
  have := le_of_corners (T := 2 ^ n • 1) (F := fun c => rk (M.erosion χ (box χ (a + b)) (2 ^ n • 1 - c)) - rk (M.Γ (box χ c)) - rk (M.Γ (box χ 1)) / 2 ^ n * f c)
    (fun c i l => ?_) (fun c l z => ?_) (le_self_add.trans big)
  · simp only [T, add_tsub_cancel_left] at this
    linarith [rk_mono (h b (le_of_add_le_add_left (T ▸ big)))]
  · obtain ⟨r, e⟩ := le_iff_exists_add.1 l
    have u := M.erosion_convex χ p r i
    have v := M.rk_double_add (isPolytope_box χ c) (χ i)
    rw [e, add_tsub_cancel_left, show c + Pi.single i 1 + Pi.single i 1 + r - c = r + Pi.single i 1 + Pi.single i 1 by ext; dsimp; omega,
      show c + Pi.single i 1 + Pi.single i 1 + r - (c + Pi.single i 1) = r + Pi.single i 1 by ext; dsimp; omega]
    simp only [map_add, box_single, one_smul] at u ⊢
    linear_combination u + v - rk (M.Γ (box χ 1)) / 2 ^ n * affine c i
  · have sec := M.sec_erosion χ p (2 ^ n • 1 - c)
    rw [show box χ (a + b) - box χ (2 ^ n • 1 - c) = box χ c - box χ 1 by
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, add_tsub_cancel_of_le l, T, add_right_comm]] at sec
    have le := (M.erosion_le χ (2 ^ n • 1 - c)).trans (M.mono (box_mono χ (show a + b ≤ 2 ^ n • 1 by rw [T]; simp)))
    let s : Finset ι := {i | c i ≠ 0}
    have z' : ∀ i ∉ s, c i = 0 := by simp [s]
    have v1 := rk_nonneg (M.Γ (box χ 1))
    have vc := rk_nonneg (M.Γ (box χ c))
    have : 0 ≤ rk (M.Γ (box χ 1)) / 2 ^ n * f c := by positivity
    rcases lt_trichotomy #s d with k | k | k
    · rw [sec.eq_bot le z' k, rk_bot]; linarith
    · linarith [sec.rk_le_box le z' k]
    obtain ⟨J, sub, card⟩ := exists_subset_card_eq k
    have : (2 ^ n) ^ (d + 1) ≤ f c := le_trans (by rw [prod_eq_pow_card (b := 2 ^ n) fun j m => by simp [z j (by simpa [s] using sub m)], card])
      (single_le_sum (f := fun J => ∏ j ∈ J, (c j : ℝ)) (fun _ _ => by positivity) (mem_powersetCard_univ.2 card))
    grw [← this, le, map_nsmul, M.rk_pow (by simp), ← vc]
    exact le_of_eq (by field_simp; ring)

theorem saturated_of_near (p : IsPolytope P) (h : ∀ φ, ∃ R, IsPolytope R ∧ ∀ N : ℕ, 0 < N → ∃ Q, IsPolytope Q ∧ N • Q ≤ R ∧
    rk (M.Γ (P + seg φ) ⊓ M.Γ (P + seg (-φ))) ≤ rk (M.Γ (P + Q))) : Saturated M.Γ P := fun φ => by
  refine (eq_of_le_of_rk_le (le_inf (M.mono (by simp [seg_nonneg])) (M.mono (by simp [seg_nonneg]))) (le_of_forall_pos_le_add fun ε e => ?_)).ge
  obtain ⟨R, r, h⟩ := h φ
  obtain ⟨n, l⟩ := M.near p r e
  obtain ⟨Q, q, a, b⟩ := h (2 ^ n) (by positivity)
  exact b.trans (l Q q a)

omit [DecidableEq ι] in
theorem _root_.Grand.Toric.exists_root (φ : ι → E) {N : ℕ} (p : 0 < N) : ∃ χ : ι → E, (∀ i, N • χ i = φ i) ∧ N • box χ 1 = box φ 1 := by
  have e i : N • (N : ℚ)⁻¹ • φ i = φ i := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
  exact ⟨_, e, by simp only [box_eq, Pi.one_apply, one_smul, smul_sum, ← seg_nsmul, e]⟩

theorem saturated_zonotope (z : IsZonotope Z) : Saturated M.Γ Z := by
  have p := z.polytope
  obtain ⟨w, n, φ, e⟩ := z.exists_sum
  refine M.saturated_of_near p fun ψ => ⟨box (Fin.cons ψ φ) 1, by simp, fun N pos => ?_⟩
  obtain ⟨χ, r, b⟩ := exists_root (Fin.cons ψ φ) pos
  replace e : Z = lin w + box χ (Fin.cons 0 fun _ => N) := by simp [e, box_eq, Fin.sum_univ_succ, -nsmul_eq_mul, ← seg_nsmul N, r]
  have := M.rk_le_of_erosion χ (a := Fin.cons 0 fun _ => N) (m := fun _ => 2 * N) (X := M.act (-w) (M.Γ (Z + seg ψ) ⊓ M.Γ (Z + seg (-ψ))))
    fun b l => (M.le_erosion χ).2 fun k u => ?_
  · refine ⟨_, by simp, b.le, ?_⟩
    rwa [M.rk_act, ← M.rk_add_lin (isPolytope_box χ _) w, map_add, add_comm _ (lin w), ← add_assoc, ← e] at this
  have low : (b 0 - k 0) • seg (χ 0) + k 0 • seg (-χ 0) ≤ box χ b - lin (pt χ k) := by
    have := pt_le_box (Fin.tail χ) (a := Fin.tail k) (b := Fin.tail b) fun _ => u _
    simp only [box_eq, pt_eq, Fin.sum_univ_succ, Fin.tail, seg_neg, map_add, map_nsmul] at this ⊢
    simp only [nsmul_eq_mul, Nat.cast_sub (u 0)] at this ⊢
    linear_combination this
  rw [OrderIso.map_inf, M.act_eq _ (by fun_prop), M.act_eq _ (by fun_prop), show ψ = N • χ 0 from (r 0).symm, ← smul_neg, seg_nsmul, seg_nsmul, map_add, map_neg]
  have s₁ := seg_nonneg (χ 0)
  have s₂ := seg_nonneg (-χ 0)
  rcases le_total (k 0) N with c | c
  · exact inf_le_of_left_le (M.mono (by
      linear_combination e + low + nsmul_nonneg s₂ (k 0) + nsmul_le_nsmul_left s₁ (show N ≤ b 0 - k 0 by have : 2 * N ≤ b 0 := l 0; omega)))
  · exact inf_le_of_right_le (M.mono (by linear_combination e + low + nsmul_nonneg s₁ (b 0 - k 0) + nsmul_le_nsmul_left s₂ c))

end Monomials

end Grand.Toric
