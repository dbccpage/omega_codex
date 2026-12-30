import Gln.GaussianModel.AllRanks.HodgeSign.ComplexClasses

namespace Grand.HodgeSignConclusion

open Limit Pointwise Filter ComplexConjugate Finset

variable {n j w : ℕ} {P : Type} [Classes n P] {z H H₀ H₁ H' H'' : P → ℝ} {y : Class P} {ε e d : ℝ}

def admissibleProducts (z : P → ℝ) (w : ℕ) (H₀ H' : P → ℝ) : Set (Class P) :=
  {cls z} * (gen H' * gen H₀ ^ (n - 1)) ∪ cls '' {D | w = 3 ∧ Dominates H' D ∧ ∀ p, 0 ≤ D p ∧ D p ≤ z p} * gen H₀ ^ n

theorem auxiliary_mono (h : IsConvex fun p => H₁ p - H₀ p) (h' : IsConvex fun p => H'' p - H' p) : admissibleProducts z w H₀ H' ⊆ admissibleProducts z w H₁ H'' :=
  Set.union_subset_union (Set.mul_subset_mul_left (Set.mul_subset_mul (gen_mono h') (gen_pow_mono h _)))
    (Set.mul_subset_mul (Set.image_mono fun _ a => ⟨a.1, a.2.1.mono h', a.2.2⟩) (gen_pow_mono h _))

theorem star_eq_self_of_mem_polarisationSet (h : y ∈ admissibleProducts z w H₀ H') : star y = y := by
  rcases h with ⟨_, rfl, _, ⟨_, ⟨u, -, rfl⟩, y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨D, -, rfl⟩, y, hy, rfl⟩ <;> simp only [star_mul', star_cl, star_of_mem_gen_pow hy]

theorem smul_mem_terms (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1) (d0 : 0 ≤ d) (hd : deg H z ≤ d)
    (a : IsConvex fun p => H p - ε⁻¹ ^ 6 * z p) (b : IsConvex fun p => H p - H₀ p) (c : IsConvex fun p => H p - e * ε * H' p) (h : y ∈ admissibleProducts z w H₀ H') :
    ((ε ^ w * e : ℝ) : ℂ) • y ∈ terms H (d * ε ^ 4) := by
  have le (k : ℕ) : |ε ^ k| ≤ 1 := (abs_of_pos (pow_pos ε0 k)).trans_le (pow_le_one₀ ε0.le ε1)
  have tz := tame_of_dominates hz.dominates
  have ε' : (ε : ℂ) ≠ 0 := by simpa using ε0.ne'
  rcases h with ⟨_, rfl, _, ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨D, ⟨rfl, hD, l⟩, rfl⟩, y, hy, rfl⟩
  · refine ⟨ε ^ (w + 5), fun p => ε⁻¹ ^ 6 * z p, (cls fun p => e * ε * u p) * y, ?_, le _, fun p => mul_nonneg (by positivity) (z0 p),
      (hz.const_mul (by positivity)).dominates.mono a, ?_, ?_⟩
    · rw [← mul_pow_sub_one hn]
      exact Set.mul_mem_mul ⟨_, (Dominates.const_mul hu (by positivity)).mono c, rfl⟩ (gen_pow_mono b _ hy)
    · grw [deg_smul tz, hd, pow_le_pow_of_le_one ε0.le ε1 (Nat.le_add_left 5 w)]
      exact le_of_eq (by field_simp)
    · simp only [cl_smul tz, cl_smul (tame_of_dominates hu), smul_mul_assoc, mul_smul_comm]
      match_scalars; field_simp; ring
  · have dD := (hD.const_mul (mul_nonneg e0 ε0.le)).mono c
    refine ⟨ε ^ 2, _, y, gen_pow_mono b _ hy, le _, fun p => mul_nonneg (by positivity) (l p).1, dD, ?_, ?_⟩
    · grw [deg_mono dD hz.dominates fun p => (mul_le_of_le_one_left (l p).1 ((mul_le_of_le_one_left ε0.le e1).trans ε1)).trans (l p).2, hd]
      exact le_of_eq (by ring)
    · simp only [cl_smul (tame_of_dominates hD), smul_mul_assoc]
      match_scalars; ring

noncomputable def pol (z : P → ℝ) (L : ℕ → P → ℝ) (ε : ℝ) (p : P) : ℝ := ε⁻¹ ^ 6 * z p + ∑ j ∈ range 13, ε ^ j * L j p

structure Ladder (z : P → ℝ) (L : ℕ → ℕ → P → ℝ) : Prop where
  dim : n ≠ 0
  fibre : IsConvex z
  nonneg (p) : 0 ≤ z p
  square : cls z * cls z = 0
  convex (i j : ℕ) : IsConvex (L i j)
  sized (j : ℕ) : Sized nat fun i => L i j
  last (i p) : 0 ≤ L i 12 p

structure Climbs (z : P → ℝ) (L : ℕ → ℕ → P → ℝ) (w : ℕ) (ξ : Class P) : Prop where
  fibre : cls z * ξ = 0
  first : Spans nat (fun i => gen (L i 0) ^ n) fun _ => ξ
  step : ∀ j ∈ range 12, Spans nat (fun i => admissibleProducts z w (L i 0) (L i (j + 1))) fun i => cls (L i j) * ξ

variable {L : ℕ → ℕ → P → ℝ} {ξ ζ : Class P}

theorem Climbs.conj (h : Climbs z L w ξ) (c : ℂ) : Climbs z L w (c • star ξ) where
  fibre := by rw [mul_smul_comm, ← star_cl, ← star_mul', h.1, star_zero, smul_zero]
  first := (h.2.star fun _ _ => star_of_mem_gen_pow).smul (.const c)
  step j hj := (((h.3 j hj).star fun _ _ => star_eq_self_of_mem_polarisationSet).smul (.const c)).congr fun i => by rw [mul_smul_comm, star_mul', star_cl]

namespace Ladder

variable (h : Ladder z L)
include h

theorem convex_sum (ε0 : 0 < ε) (i s) : IsConvex fun p => ∑ j ∈ s, ε ^ j * L i j p := .sum fun j _ => (h.convex i j).const_mul (by positivity)

theorem convex_pol (ε0 : 0 < ε) (i) : IsConvex (pol z (L i) ε) := (h.fibre.const_mul (by positivity)).add (h.convex_sum ε0 i _)

theorem convex_sub (ε0 : 0 < ε) (i) (hj : j ≤ 12) : IsConvex fun p => pol z (L i) ε p - ε ^ j * L i j p :=
  ((h.fibre.const_mul (c := ε⁻¹ ^ 6) (by positivity)).add (h.convex_sum ε0 i ((range 13).erase j))).congr fun p => by
    rw [sum_erase_eq_sub (mem_range_succ_iff.2 hj), pol, add_sub_assoc]

theorem degrees : ∃ d : ℕ → ℝ, Bounded nat d ∧ (∀ i, 1 ≤ d i) ∧
    ∀ i, ∀ ε ∈ Set.Ioc 0 1, deg (pol z (L i) ε) z ≤ d i ∧ ε ^ 6 * deg (pol z (L i) ε) (L i 12) ≤ d i := by
  let R (a : ℕ × Set.Ioc (0 : ℝ) 1) := nat a.1
  have bL (j) : Bounded R fun a => cls (L a.1 j) :=
    (Std.reg (𝓢 := thin nat all fun _ => majorant) ⟨(h.convex · j), h.sized j, h.sized j⟩).mild.bounded.comp Prod.fst
  have bε : Bounded R fun a => a.2.1 := .of_le_const 1 fun a => (abs_of_pos a.2.2.1).trans_le a.2.2.2
  obtain ⟨b, bb, eb⟩ : ∃ b, Bounded R b ∧ ∀ a, cls (pol z (L a.1) a.2.1) = ((a.2.1⁻¹ ^ 6 : ℝ) : ℂ) • cls z + b a := by
    refine ⟨_, .sum (s := range 13) fun j _ => bounded_smul (bε.pow j).ofReal (bL j), fun ⟨i, ε, ε0, _⟩ => ?_⟩
    have t {u : P → ℝ} (h : IsConvex u) := tame_of_dominates h.dominates
    unfold pol
    rw [cl_add (t (h.fibre.const_mul (by positivity))) (t (h.convex_sum ε0 i _)), cl_smul (t h.fibre), cl_sum fun j => t ((h.convex i j).const_mul (by positivity))]
    simp only [cl_smul (t (h.convex _ _))]
  have pow (c : ℂ) (b : Class P) (k : ℕ) : (c • cls z + b) ^ (k + 1) = b ^ (k + 1) + c • (cls z * ((k + 1) * b ^ k)) := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Algebra.smul_def, Nat.cast_succ]
      linear_combination algebraMap ℂ _ c ^ 2 * (k + 1) * b ^ k * h.square
  obtain ⟨k, hk⟩ : ∃ k, 2 * n - 1 = k + 1 := ⟨2 * n - 2, by have := h.dim; omega⟩
  have h1 : Bounded R fun a => cls z * cls (pol z (L a.1) a.2.1) ^ (2 * n - 1) := by
    simp only [eb, hk, pow, mul_add, mul_smul_comm, ← mul_assoc, h.square, zero_mul, smul_zero, add_zero]
    fun_prop
  have h2 : Bounded R fun a => ((a.2.1 ^ 6 : ℝ) : ℂ) • (cls (L a.1 12) * cls (pol z (L a.1) a.2.1) ^ (2 * n - 1)) := by
    have (a : Set.Ioc (0 : ℝ) 1) : a.1 * a.1⁻¹ = 1 := mul_inv_cancel₀ a.2.1.ne'
    simp only [eb, hk, pow, mul_add, mul_smul_comm, smul_add, smul_smul, ← Complex.ofReal_mul, ← mul_pow, this]
    exact (bounded_smul (bε.pow 6).ofReal (by fun_prop)).add (bounded_smul (.const _) (by fun_prop))
  obtain ⟨C, hC⟩ := ((bounded_num h1).norm.max (bounded_num h2).norm).exists_le
  refine ⟨_, Bounded.self.big.pow C, fun i => one_le_pow₀ (one_le_big _), fun i ε hε => ?_⟩
  obtain ⟨a, b⟩ := max_le_iff.1 (hC ⟨i, ε, hε⟩)
  exact ⟨(Complex.re_le_norm _).trans a, by simpa only [map_smul, smul_eq_mul, Complex.re_ofReal_mul, deg] using (Complex.re_le_norm _).trans b⟩

theorem cost (c : Climbs z L w ξ) : ∃ N, Bounded nat N ∧ ∀ ε d : ℕ → ℝ, (∀ i, ε i ∈ Set.Ioc 0 1) → (∀ i, 0 ≤ d i) →
    (∀ i, deg (pol z (L i) (ε i)) z ≤ d i ∧ ε i ^ 6 * deg (pol z (L i) (ε i)) (L i 12) ≤ d i) →
    (Within nat N (fun i => gen (pol z (L i) (ε i)) ^ n) fun i => ((ε i ^ w : ℝ) : ℂ) • ξ) ∧
    Within nat N (fun i => terms (pol z (L i) (ε i)) (d i * ε i ^ 4)) fun i => cls (pol z (L i) (ε i)) * ((ε i ^ w : ℝ) : ℂ) • ξ := by
  obtain ⟨N₀, b₀, w₀⟩ := c.first.out
  choose! N bN wN using fun j hj => (c.step j hj).out
  refine ⟨_, b₀.max ((Bounded.sum bN).add b₀), fun ε d hε d0 hd => ?_⟩
  have ε0 (i) := (hε i).1
  have le (i) (k : ℕ) := pow_le_one₀ (n := k) (ε0 i).le (hε i).2
  have bε : Bounded nat ε := .of_le_const 1 fun i => (abs_of_pos (ε0 i)).trans_le (hε i).2
  have above (i) : IsConvex fun p => pol z (L i) (ε i) p - L i 0 p := by simpa using h.convex_sub (ε0 i) i (Nat.zero_le _)
  have t {u : P → ℝ} (h : IsConvex u) := tame_of_dominates h.dominates
  constructor
  · refine (w₀.smul_left (bε.pow w).ofReal fun i y hy => ?_).mono (fun _ => le_max_left _ _) fun i => gen_pow_mono (above i) n
    rw [← mul_pow_sub_one h.dim] at hy ⊢
    obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := hy
    rw [← smul_mul_assoc, ← cl_smul (tame_of_dominates hu)]
    exact Set.mul_mem_mul ⟨_, Dominates.shrink hu ((abs_of_pos (pow_pos (ε0 i) w)).trans_le (le i w)), rfl⟩ hy
  refine (Within.mono (.add (.sum fun j hj => (wN j hj).smul_left ((bε.pow w).mul (bε.pow j)).ofReal fun i y hy => ?_)
    (w₀.mul_left (X' := fun i => ((ε i ^ w * ε i ^ 12 : ℝ) : ℂ) • cls (L i 12)) ?_ fun i y hy => ?_)) (fun _ => le_max_right _ _) fun _ => subset_rfl).congr fun i => ?_
  · exact smul_mem_terms h.dim h.fibre h.nonneg (ε0 i) (hε i).2 (pow_pos (ε0 i) j).le (le i j) (d0 i) (hd i).1
      ((h.convex_sum (ε0 i) i (range 13)).congr fun p => by simp only [pol, add_sub_cancel_left]) (above i) (h.convex_sub (ε0 i) i (mem_range.1 hj)) hy
  · exact bounded_smul ((bε.pow w).mul (bε.pow 12)).ofReal (Std.reg (𝓢 := thin nat all fun _ => majorant) ⟨(h.convex · 12), h.sized 12, h.sized 12⟩).mild.bounded
  · have p := ε0 i
    refine ⟨ε i ^ w, fun p => ε i ^ 12 * L i 12 p, y, gen_pow_mono (above i) n hy, (abs_of_pos (pow_pos p w)).trans_le (le i w),
      fun p => mul_nonneg (by positivity) (h.last i p), ((h.convex i 12).const_mul (by positivity)).dominates.mono (h.convex_sub p i le_rfl), ?_, ?_⟩
    · have := d0 i
      calc _ = (ε i ^ w) ^ 2 * ε i ^ 2 * (ε i ^ 6 * deg (pol z (L i) (ε i)) (L i 12) * ε i ^ 4) := by rw [deg_smul (t (h.convex i 12))]; ring
        _ ≤ _ := by grw [(hd i).2, le i w, le i 2]; simp
    · simp only [cl_smul (t (h.convex i 12)), smul_mul_assoc, Complex.ofReal_mul, mul_smul]
  · have p := ε0 i
    unfold pol
    rw [cl_add (t (h.fibre.const_mul (by positivity))) (t (h.convex_sum p i _)), cl_smul (t h.fibre), cl_sum fun j => t ((h.convex i j).const_mul (by positivity)),
      sum_range_succ _ 12, mul_smul_comm]
    simp only [cl_smul (t (h.convex _ _)), add_mul, sum_mul, smul_mul_assoc, c.fibre, smul_zero, zero_add, smul_add, smul_sum, Complex.ofReal_mul, mul_smul]

theorem cross_nonneg (a : Climbs z L 0 ξ) (b : Climbs z L 3 ζ) (iso : num (ξ * star ξ) = 0) : 0 ≤ (-1) ^ n * (num (ξ * star ζ)).re := by
  by_contra! neg
  obtain ⟨c, hc⟩ := sign_within P
  obtain ⟨d, bd, d1, hd⟩ := h.degrees
  obtain ⟨N, bN, hN⟩ := h.cost a
  obtain ⟨N', bN', hN'⟩ := h.cost b
  set x := (-1) ^ n * (num (ξ * star ζ)).re with hx
  obtain ⟨y, hy⟩ : ∃ y, y = (-1) ^ n * (num (ζ * star ζ)).re := ⟨_, rfl⟩
  obtain ⟨ε, hε, bi, small⟩ : ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Set.Ioc 0 1) ∧ (Bounded nat fun i => (ε i)⁻¹) ∧ ∀ i, ((big (N i + N' i) ^ c + 1) * d i + |y|) * ε i ≤ -x := by
    refine ⟨fun i => (big (((big (N i + N' i) ^ c + 1) * d i + |y|) / -x))⁻¹, fun i => ⟨inv_pos.2 (big_pos _), inv_le_one_of_one_le₀ (one_le_big _)⟩, ?_, fun i => ?_⟩
    · simp only [inv_inv]; fun_prop
    · rw [mul_inv_le_iff₀ (big_pos _), ← div_le_iff₀' (neg_pos.2 neg)]
      exact le_big _
  have ε0 (i) := (hε i).1
  have d0 (i) := zero_lt_one.trans_le (d1 i)
  have bε : Bounded nat ε := .of_le_const 1 fun i => (abs_of_pos (ε0 i)).trans_le (hε i).2
  obtain ⟨a1, a2⟩ := hN ε d hε (fun i => (d0 i).le) fun i => hd i _ (hε i)
  obtain ⟨b1, b2⟩ := hN' ε d hε (fun i => (d0 i).le) fun i => hd i _ (hε i)
  have sized (k) : Sized nat fun i p => ∑ j ∈ range k, ε i ^ j * L i j p := by
    induction k with
    | zero => exact .zero
    | succ k ih => simpa only [sum_range_succ] using ih.add ((h.sized k).smul (bε.pow k))
  obtain ⟨i, hi⟩ := (hc (fun i => h.convex_pol (ε0 i) i) (((mild_const (tame_of_dominates h.fibre.dominates)).sized.smul (bi.pow 6)).add (sized 13))
    ((bounded_smul (bε.pow 0).ofReal (.const ξ)).add (bounded_smul (bε.pow 3).ofReal (.const ζ))) (bN.add bN').big (fun _ => two_le_big _)
    (by simpa only [mul_inv, inv_pow] using (Bounded.inv_of_le zero_lt_one d1).mul (bi.pow 4)) (fun i => mul_pos (d0 i) (pow_pos (ε0 i) 4))
    ((a1.add b1).mono (fun _ => le_big _) fun _ => subset_rfl) (((a2.add b2).mono (fun _ => le_big _) fun _ => subset_rfl).congr fun _ => mul_add ..)).exists
  have swap : (num (ζ * star ξ)).re = (num (ξ * star ζ)).re := by rw [← star_star ζ, ← star_mul, num_star]; simp
  simp only [pow_zero, Complex.ofReal_one, one_smul, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, iso, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, swap, zero_add] at hi
  have p := ε0 i
  have h1 := mul_le_mul_of_nonneg_left (small i) (pow_pos p 3).le
  have h2 : ε i ^ 6 * y ≤ ε i ^ 4 * |y| := by grw [← pow_le_pow_of_le_one p.le (hε i).2 (show 4 ≤ 6 by simp), ← le_abs_self]
  have h3 := mul_neg_of_pos_of_neg (pow_pos p 3) neg
  rw [hx] at h1 h3
  nth_rw 1 [hy] at h2
  linarith

theorem orthogonal (a : Climbs z L 0 ξ) (b : Climbs z L 3 ζ) (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 := by
  have (c : ℂ) := h.cross_nonneg a (b.conj (star c)) iso
  simp only [star_smul, star_star, mul_smul_comm, map_smul, smul_eq_mul] at this
  by_contra ne
  have h1 := this (1 / num (ξ * ζ))
  have h2 := this (-1 / num (ξ * ζ))
  rw [div_mul_cancel₀ _ ne] at h1 h2
  rcases neg_one_pow_eq_or ℝ n with e | e
  · norm_num [e] at h2
  · norm_num [e] at h1

end Ladder

end Grand.HodgeSignConclusion
