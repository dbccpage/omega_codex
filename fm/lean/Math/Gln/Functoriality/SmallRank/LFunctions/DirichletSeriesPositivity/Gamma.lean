import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Statement
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
section
open Filter Topology Complex
namespace DirichletSeriesPositivity

open Classical in
noncomputable def pole (y : ℂ) : ℤ := if ∃ n : ℕ, y = -n then 1 else 0

def HasOrd (f : ℂ → ℂ) (x : ℂ) (n : ℤ) : Prop := MeromorphicAt f x ∧ meromorphicOrderAt f x = n

theorem HasOrd.mul {f g x m n} (hf : HasOrd f x m) (hg : HasOrd g x n) :
    HasOrd (fun s => f s * g s) x (m + n) :=
  ⟨hf.1.mul hg.1, (meromorphicOrderAt_mul hf.1 hg.1).trans (by rw [hf.2, hg.2]; rfl)⟩
theorem HasOrd.inv {f x m} (hf : HasOrd f x m) : HasOrd (fun s => (f s)⁻¹) x (-m) :=
  ⟨hf.1.inv, (meromorphicOrderAt_inv (f := f)).trans (by rw [hf.2]; rfl)⟩
theorem HasOrd.div {f g x m n} (hf : HasOrd f x m) (hg : HasOrd g x n) :
    HasOrd (fun s => f s / g s) x (m - n) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hg.inv
theorem hasOrd_zero {f : ℂ → ℂ} {x} (hf : AnalyticAt ℂ f x) (h : f x ≠ 0) : HasOrd f x 0 :=
  ⟨hf.meromorphicAt, by rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.2 h]; rfl⟩
theorem HasOrd.aff {f n} {a b x : ℂ} (ha : a ≠ 0) (hf : HasOrd f (a * x + b) n) :
    HasOrd (fun s => f (a * s + b)) x n := by
  have g : AnalyticAt ℂ (fun s => a * s + b) x := by fun_prop
  refine ⟨MeromorphicAt.comp_analyticAt (g := fun s => a * s + b) hf.1 g, ?_⟩
  rw [← hf.2]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) g (by simpa using ha)
theorem HasOrd.prod {α : Type} (M : Multiset α) (F : α → ℂ → ℂ) (n : α → ℤ) (x : ℂ)
    (h : ∀ c, HasOrd (F c) x (n c)) :
    HasOrd (fun s => (M.map fun c => F c s).prod) x (M.map n).sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using hasOrd_zero (f := fun _ => (1 : ℂ)) analyticAt_const one_ne_zero
  | cons a M ih => simpa using (h a).mul ih

theorem hasOrd_invGamma (y : ℂ) : HasOrd (fun s => (Gamma s)⁻¹) y (pole y) := by
  have an : ∀ y, AnalyticAt ℂ (fun s => (Gamma s)⁻¹) y := differentiable_one_div_Gamma.analyticAt
  have step : ∀ (y : ℂ) m n, HasOrd (fun s => s) y m → HasOrd (fun s => (Gamma s)⁻¹) (y + 1) n →
      HasOrd (fun s => (Gamma s)⁻¹) y (m + n) := by
    intro y m n h1 h2
    have := h1.mul (HasOrd.aff (a := 1) (b := 1) (x := y) one_ne_zero (by simpa using h2))
    simpa only [one_mul, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one] using this
  unfold pole
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    induction n with
    | zero =>
      exact step _ 1 0 (by
          rw [Nat.cast_zero, neg_zero]; exact ⟨by fun_prop, meromorphicOrderAt_id (𝕜 := ℂ)⟩)
        (hasOrd_zero (an _) (by simp))
    | succ n ih =>
      refine step _ 0 1 (hasOrd_zero (by fun_prop) ?_) (by simpa using ih)
      exact neg_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)
  · exact hasOrd_zero (an _) (inv_ne_zero (Gamma_ne_zero fun n hn => h ⟨n, hn⟩))

theorem hasOrd_Gamma (y : ℂ) : HasOrd Gamma y (-pole y) := by
  simpa using (hasOrd_invGamma y).inv

theorem hasOrd_GammaR (y : ℂ) : HasOrd Gammaℝ y (-pole (y / 2)) := by
  have pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : HasOrd (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) y 0 :=
    hasOrd_zero (Differentiable.analyticAt (fun s => (by fun_prop : DifferentiableAt ℂ
      (fun s : ℂ => -s / 2) s).const_cpow (.inl pi)) y) (by simp [pi])
  have b := a.mul (HasOrd.aff (a := 1 / 2) (b := 0) (x := y) (by norm_num) (hasOrd_Gamma _))
  have e : ∀ s : ℂ, 1 / 2 * s + 0 = s / 2 := fun s => by ring
  simpa only [e, zero_add, ← Gammaℝ_def] using b

theorem hasOrd_GammaC (y : ℂ) : HasOrd Gammaℂ y (-pole y) := by
  have pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have a : HasOrd (fun s : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-s)) y 0 :=
    hasOrd_zero (Differentiable.analyticAt (fun s => ((by fun_prop : DifferentiableAt ℂ
      (fun s : ℂ => -s) s).const_cpow (.inl pi)).const_mul 2) y) (by simp [pi])
  simpa only [zero_add, ← Gammaℂ_def] using a.mul (hasOrd_Gamma y)

noncomputable def o1 (j : Bool) (x : ℂ) (c : Bool × ℂ) : ℤ :=
  pole ((x + c.2 + (xor c.1 j).toNat) / 2) - pole ((1 - x - c.2 + (xor c.1 j).toNat) / 2)
noncomputable def o2 (x : ℂ) (c : ℕ+ × ℂ) : ℤ :=
  pole (x + c.2 + ((c.1 : ℕ) : ℂ) / 2) - pole (1 - x - c.2 + ((c.1 : ℕ) : ℂ) / 2)

theorem quot_ord {G : ℂ → ℂ} {p : ℂ → ℤ} (h : ∀ y, HasOrd G y (-p y)) (t e x : ℂ) :
    HasOrd (fun s => G (1 - s - t + e) / G (s + t + e)) x (p (x + t + e) - p (1 - x - t + e)) := by
  have a := (HasOrd.aff (a := -1) (b := 1 - t + e) (x := x) (by norm_num) (h _)).div
    (HasOrd.aff (a := 1) (b := t + e) (x := x) one_ne_zero (h _))
  have e1 : ∀ s : ℂ, -1 * s + (1 - t + e) = 1 - s - t + e := fun s => by ring
  have e2 : ∀ s : ℂ, 1 * s + (t + e) = s + t + e := fun s => by ring
  simp only [e1, e2] at a
  convert a using 1
  ring

theorem gam_ord (φ : RealWeilSemisimpleRep) (j : Bool) (x : ℂ) :
    meromorphicOrderAt (gam φ j) x = (((φ.1.map (o1 j x)).sum + (φ.2.map (o2 x)).sum : ℤ)) :=
  ((HasOrd.prod φ.1 _ (o1 j x) x fun c => quot_ord hasOrd_GammaR c.2 _ x).mul
    (HasOrd.prod φ.2 _ (o2 x) x fun c => quot_ord hasOrd_GammaC c.2 _ x)).2

theorem pole_of_pos {y : ℂ} (h : 0 < y.re) : pole y = 0 :=
  if_neg fun ⟨n, hn⟩ => by
    rw [hn] at h; simp at h; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

open Classical in
theorem pole_succ (y : ℂ) : pole y = pole (y + 1) + if y = 0 then 1 else 0 := by
  by_cases h : y = 0
  · subst h
    rw [pole_of_pos (y := 0 + 1) (by simp), pole, if_pos ⟨0, by simp⟩]; simp
  · rw [if_neg h, add_zero]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨_ | n, hn⟩
      · simp [h] at hn
      · exact ⟨n, by rw [hn]; push_cast; ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by push_cast; linear_combination hn⟩

theorem pole_duplication (y : ℂ) : pole (y / 2) + pole ((y + 1) / 2) = pole y := by
  unfold pole
  by_cases a : ∃ n : ℕ, y / 2 = -n <;> by_cases b : ∃ n : ℕ, (y + 1) / 2 = -n
  · obtain ⟨m, hm⟩ := a
    obtain ⟨n, hn⟩ := b
    have : (2 * m : ℂ) = 2 * n + 1 := by linear_combination 2 * hm - 2 * hn
    have : 2 * m = 2 * n + 1 := by exact_mod_cast this
    omega
  · rw [if_pos a, if_neg b, if_pos (a.elim fun n hn =>
      ⟨2 * n, by push_cast; linear_combination 2 * hn⟩)]; rfl
  · rw [if_neg a, if_pos b, if_pos (b.elim fun n hn =>
      ⟨2 * n + 1, by push_cast; linear_combination 2 * hn⟩)]; rfl
  · rw [if_neg a, if_neg b, if_neg]; · rfl
    rintro ⟨n, hn⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact a ⟨k, by rw [hn]; push_cast; ring⟩
    · exact b ⟨k, by rw [hn]; push_cast; ring⟩

end DirichletSeriesPositivity
end
section
open Filter Topology Complex
namespace DirichletSeriesPositivity
open scoped Classical

theorem o1_a (x : ℂ) (c : Bool × ℂ) :
    o1 false x c + o1 true x c - (o1 false (x + 1) c + o1 true (x + 1) c)
      = 2 * if c.2 = -x then 1 else 0 := by
  have s : ∀ x, o1 false x c + o1 true x c = pole (x + c.2) - pole (1 - x - c.2) := by
    intro x
    rw [← pole_duplication (x + c.2), ← pole_duplication (1 - x - c.2)]
    obtain ⟨_ | _, t⟩ := c <;> simp [o1] <;> ring
  rw [s, s, pole_succ (x + c.2), pole_succ (1 - (x + 1) - c.2),
    show 1 - (x + 1) - c.2 + 1 = 1 - x - c.2 by ring, show x + 1 + c.2 = x + c.2 + 1 by ring,
    if_congr (show x + c.2 = 0 ↔ c.2 = -x from ⟨fun h => by linear_combination h,
      fun h => by linear_combination h⟩) rfl rfl,
    if_congr (show 1 - (x + 1) - c.2 = 0 ↔ c.2 = -x from ⟨fun h => by linear_combination -h,
      fun h => by linear_combination -h⟩) rfl rfl]
  ring

theorem o2_a (x : ℂ) (c : ℕ+ × ℂ) : o2 x c - o2 (x + 1) c
      = (if c.2 + ((c.1 : ℕ) : ℂ) / 2 = -x then 1 else 0)
        + if c.2 - ((c.1 : ℕ) : ℂ) / 2 = -x then 1 else 0 := by
  unfold o2
  generalize ((c.1 : ℕ) : ℂ) / 2 = k
  rw [pole_succ (x + c.2 + k), pole_succ (1 - (x + 1) - c.2 + k),
    show 1 - (x + 1) - c.2 + k + 1 = 1 - x - c.2 + k by ring,
    show x + 1 + c.2 + k = x + c.2 + k + 1 by ring,
    if_congr (show x + c.2 + k = 0 ↔ c.2 + k = -x from ⟨fun h => by linear_combination h,
      fun h => by linear_combination h⟩) rfl rfl,
    if_congr (show 1 - (x + 1) - c.2 + k = 0 ↔ c.2 - k = -x from
      ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩) rfl rfl]
  ring

theorem o1_b (t : ℂ) (c : Bool × ℂ) (ht : |t.re| < 1 / 2) (hc : |c.2.re| < 1 / 2) :
    o1 false (-t) c - o1 true (-t) c
      = (if c = (false, t) then 1 else 0) - if c = (true, t) then 1 else 0 := by
  rw [abs_lt] at ht hc
  have a : pole ((-t + c.2) / 2) = if c.2 = t then 1 else 0 := by
    rw [pole_succ, pole_of_pos (by simp; linarith), zero_add]
    exact if_congr ⟨fun h => by linear_combination 2 * h, fun h => by rw [h]; simp⟩ rfl rfl
  have b : pole ((-t + c.2 + 1) / 2) = 0 := pole_of_pos (by simp; linarith)
  have d : pole ((1 + t - c.2) / 2) = 0 := pole_of_pos (by simp; linarith)
  have e : pole ((1 + t - c.2 + 1) / 2) = 0 := pole_of_pos (by simp; linarith)
  obtain ⟨_ | _, u⟩ := c <;> simp only at a b d e <;> simp [o1, a, b, d, e]

theorem count_map_sum {α β : Type} [DecidableEq β] (M : Multiset α) (f : α → β) (b : β) :
    ((M.map f).count b : ℤ) = (M.map fun c => if f c = b then (1 : ℤ) else 0).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ← ih, eq_comm (a := b)]
    push_cast; ring

noncomputable def dv (φ : RealWeilSemisimpleRep) (j : Bool) (x : ℂ) : ℤ := (φ.1.map (o1 j x)).sum + (φ.2.map (o2 x)).sum

theorem dv_sum_sub_shift_eq_count (φ : RealWeilSemisimpleRep) (x : ℂ) :
    dv φ false x + dv φ true x - (dv φ false (x + 1) + dv φ true (x + 1))
      = 2 * (holomorphicExponents φ).count (-x) := by
  simp only [holomorphicExponents, Multiset.count_add]
  push_cast
  simp only [count_map_sum]
  rw [add_assoc (Multiset.sum _), ← Multiset.sum_map_add, mul_add, ← Multiset.sum_map_mul_left]
  simp only [← o1_a, ← o2_a, Multiset.sum_map_sub, Multiset.sum_map_add, dv]
  ring

theorem dv_sub_eq_count_sub_count (φ : RealWeilSemisimpleRep) (h : SmallExp φ) (t : ℂ) (ht : |t.re| < 1 / 2) :
    dv φ false (-t) - dv φ true (-t) = φ.1.count (false, t) - φ.1.count (true, t) := by
  have := fun b => count_map_sum φ.1 id b
  simp only [id, Multiset.map_id'] at this
  rw [this, this, ← Multiset.sum_map_sub,
    ← Multiset.map_congr rfl fun c hc => o1_b t c ht (h.1 c hc), Multiset.sum_map_sub, dv, dv]
  ring

theorem pairs_unique (A B : Multiset (ℂ × ℂ))
    (hA : ∀ x, A.count x.swap = A.count x) (hB : ∀ x, B.count x.swap = B.count x)
    (hs : ∀ x ∈ A + B, (∃ n : ℤ, x.1 - x.2 = n) ∧ |(x.1 + x.2).re| < 1)
    (h : A.map Prod.fst = B.map Prod.fst) : A = B := by
  have h1 : (A - B).map Prod.fst = (B - A).map Prod.fst := by
    have := h
    rw [← Multiset.sub_add_inter A B, Multiset.map_add] at this
    conv_rhs at this => rw [← Multiset.sub_add_inter B A, Multiset.map_add, Multiset.inter_comm]
    exact add_right_cancel this
  have step : ∀ x, A.count x ≠ B.count x → ∃ y, A.count y ≠ B.count y ∧ y.1 = x.1 ∧ y ≠ x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have : x.1 ∈ (A - B).map Prod.fst :=
        h1 ▸ Multiset.mem_map_of_mem _ (Multiset.mem_sub.2 hx)
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 this
      rw [Multiset.mem_sub] at hy
      exact ⟨y, hy.ne', e, fun h => by rw [h] at hy; omega⟩
    · have : x.1 ∈ (B - A).map Prod.fst :=
        h1 ▸ Multiset.mem_map_of_mem _ (Multiset.mem_sub.2 hx)
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 this
      rw [Multiset.mem_sub] at hy
      exact ⟨y, hy.ne, e, fun h => by rw [h] at hy; omega⟩
  have mem : ∀ x, A.count x ≠ B.count x → x ∈ A + B := fun x hx => by
    rw [← Multiset.count_pos, Multiset.count_add]; omega
  have gap : ∀ x y, x ∈ A + B → y ∈ A + B → y.1 = x.1 → y ≠ x → 1 ≤ |x.2.re - y.2.re| := by
    intro x y hx hy e ne
    obtain ⟨m, hm⟩ := (hs x hx).1
    obtain ⟨n, hn⟩ := (hs y hy).1
    have d : x.2 - y.2 = ((n - m : ℤ) : ℂ) := by push_cast; linear_combination hn - hm - e
    have : n - m ≠ 0 := fun h0 => ne (Prod.ext e (by rw [h0] at d; linear_combination -d))
    rw [← sub_re, d, intCast_re]
    exact_mod_cast Int.one_le_abs this
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x, A.count x ≠ B.count x := by
    by_contra h0
    exact hne (Multiset.ext.2 fun x => not_not.1 fun hx => h0 ⟨x, hx⟩)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    ((A + B).toFinset.filter fun x => A.count x ≠ B.count x) (fun x => x.1.re)
    ⟨x0, by simp only [Finset.mem_filter, Multiset.mem_toFinset]; exact ⟨mem _ hx0, hx0⟩⟩
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx hmax
  have fin : ∀ x y : ℂ × ℂ, A.count x ≠ B.count x → A.count y ≠ B.count y → y.1 = x.1 →
      (∀ z, A.count z ≠ B.count z → z.1.re ≤ x.1.re) → x.2.re + 1 ≤ y.2.re → False := by
    intro x y hx hy e mx le
    obtain ⟨w, hw, e', ne⟩ := step x.swap (by rwa [hA, hB])
    have g := gap _ _ (mem _ (by rwa [hA, hB])) (mem _ hw) e' ne
    have m := mx w.swap (by rwa [hA, hB])
    have s1 := (hs _ (mem _ hw)).2
    have s2 := (hs _ (mem _ hy)).2
    simp only [Prod.fst_swap, Prod.snd_swap, add_re, e, e'] at g m s1 s2
    rw [abs_of_nonneg (by linarith)] at g
    rw [abs_lt] at s1 s2
    linarith
  obtain ⟨y, hy, e, ne⟩ := step x hx.2
  have mx : ∀ z, A.count z ≠ B.count z → z.1.re ≤ x.1.re := fun z hz => hmax z ⟨mem _ hz, hz⟩
  rcases le_abs.1 (gap x y hx.1 (mem _ hy) e ne) with g | g
  · exact fin y x hy hx.2 e.symm (by rwa [e]) (by linarith)
  · exact fin x y hx.2 hy e mx (by linarith)

noncomputable def g1 (c : ℕ+ × ℂ) : ℂ × ℂ := (c.2 + ((c.1 : ℕ) : ℂ) / 2, c.2 - ((c.1 : ℕ) : ℂ) / 2)
noncomputable def PP (φ : RealWeilSemisimpleRep) : Multiset (ℂ × ℂ) :=
  φ.1.map (fun c => (c.2, c.2)) + φ.2.map g1 + φ.2.map fun c => (g1 c).swap

theorem map_fst_pp (φ : RealWeilSemisimpleRep) : (PP φ).map Prod.fst = holomorphicExponents φ := by
  simp [PP, holomorphicExponents, g1, Function.comp_def]
theorem count_swap_pp (φ : RealWeilSemisimpleRep) (x : ℂ × ℂ) : (PP φ).count x.swap = (PP φ).count x := by
  have : (PP φ).map Prod.swap = PP φ := by
    simp only [PP, Multiset.map_add, Multiset.map_map, Function.comp_def, Prod.swap_prod_mk,
      Prod.swap_swap]
    abel
  conv_lhs => rw [← this]
  exact Multiset.count_map_eq_count' _ _ Prod.swap_injective _
theorem pp_sub_int_and_abs_re_lt_one (φ : RealWeilSemisimpleRep) (h : SmallExp φ) :
    ∀ x ∈ PP φ, (∃ n : ℤ, x.1 - x.2 = n) ∧ |(x.1 + x.2).re| < 1 := by
  intro x hx
  simp only [PP, Multiset.mem_add, Multiset.mem_map] at hx
  rcases hx with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
  · have := abs_lt.1 (h.1 c hc)
    exact ⟨⟨0, by simp⟩, by rw [abs_lt]; simp; constructor <;> linarith⟩
  · have := abs_lt.1 (h.2 c hc)
    exact ⟨⟨(c.1 : ℕ), by simp [g1]⟩, by rw [abs_lt]; simp [g1]; constructor <;> linarith⟩
  · have := abs_lt.1 (h.2 c hc)
    exact ⟨⟨-(c.1 : ℕ), by simp [g1]; ring⟩, by rw [abs_lt]; simp [g1]; constructor <;> linarith⟩
theorem g1_re (c : ℕ+ × ℂ) : (g1 c).2.re < (g1 c).1.re := by
  have : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast c.1.pos
  simp [g1]; linarith
theorem filter_pp_re_lt (φ : RealWeilSemisimpleRep) : (PP φ).filter (fun x => x.2.re < x.1.re) = φ.2.map g1 := by
  simp only [PP, Multiset.filter_add]
  rw [Multiset.filter_eq_nil.2, Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2]
  · simp
  all_goals
    intro x hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
    first | exact g1_re c | exact lt_asymm (g1_re c) | exact lt_irrefl _
theorem g1_inj : Function.Injective g1 := by
  rintro ⟨k, u⟩ ⟨l, w⟩ h
  obtain ⟨a, b⟩ := Prod.ext_iff.1 h
  simp only [g1] at a b
  have : ((k : ℕ) : ℂ) = (l : ℕ) := by linear_combination a - b
  exact Prod.ext (PNat.eq (by exact_mod_cast this)) (by simp only; linear_combination (a + b) / 2)
theorem count_snd (M : Multiset (Bool × ℂ)) (t : ℂ) :
    (M.map Prod.snd).count t = M.count (false, t) + M.count (true, t) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    obtain ⟨_ | _, u⟩ := a <;> simp [Multiset.count_cons, ih] <;> ring

theorem lemma102 : RealGammaDivisorRigidity := by
  intro φ φ' h
  have hd : ∀ j x, dv φ j x = dv φ' j x := fun j x => by
    have := h j x
    rw [gam_ord, gam_ord] at this
    exact_mod_cast this
  have ha : holomorphicExponents φ = holomorphicExponents φ' := Multiset.ext.2 fun p => by
    have a := dv_sum_sub_shift_eq_count φ (-p)
    rw [hd, hd, hd, hd, dv_sum_sub_shift_eq_count, neg_neg] at a
    omega
  refine ⟨ha, fun s s' => ?_⟩
  have e := pairs_unique _ _ (count_swap_pp φ) (count_swap_pp φ') (fun x hx =>
    (Multiset.mem_add.1 hx).elim (pp_sub_int_and_abs_re_lt_one φ s x) (pp_sub_int_and_abs_re_lt_one φ' s' x)) (by rw [map_fst_pp, map_fst_pp, ha])
  have e2 : φ.2 = φ'.2 := Multiset.map_injective g1_inj (by rw [← filter_pp_re_lt, ← filter_pp_re_lt, e])
  have e1 : φ.1.map Prod.snd = φ'.1.map Prod.snd := by
    simp only [holomorphicExponents, e2] at ha
    exact add_right_cancel (add_right_cancel ha)
  refine Prod.ext (Multiset.ext.2 fun ⟨b, t⟩ => ?_) e2
  by_cases ht : |t.re| < 1 / 2
  · have a := dv_sub_eq_count_sub_count φ s t ht
    rw [hd, hd, dv_sub_eq_count_sub_count φ' s' t ht] at a
    have c := count_snd φ.1 t
    rw [e1, count_snd] at c
    cases b <;> omega
  · rw [Multiset.count_eq_zero.2 fun h => ht (s.1 _ h),
      Multiset.count_eq_zero.2 fun h => ht (s'.1 _ h)]

end DirichletSeriesPositivity
end
section
open Finset
namespace DirichletSeriesPositivity

theorem expansionDigit_step (t q c j : ℕ) : t * expansionDigit t q c j + res t q c (j + 1) = q * res t q c j := by
  have : res t q c (j + 1) = q * res t q c j % t := by
    simp only [res, Nat.mul_mod_mod]; congr 1; ring
  rw [this, expansionDigit]; exact Nat.div_add_mod _ _

theorem digit_sum_add_res_eq_pow_mul_res (t q c j n : ℕ) :
    t * ∑ i ∈ range n, expansionDigit t q c (j + (n - 1 - i)) * q ^ i + res t q c (j + n)
      = q ^ n * res t q c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have : ∑ i ∈ range n, expansionDigit t q c (j + (n + 1 - 1 - (i + 1))) * q ^ (i + 1)
        = q * ∑ i ∈ range n, expansionDigit t q c (j + (n - 1 - i)) * q ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]; ring
    rw [this, pow_succ', mul_assoc, ← ih, mul_add q, ← expansionDigit_step t q c (j + n)]
    simp only [add_tsub_cancel_right, tsub_zero, pow_zero, mul_one, add_assoc]
    ring

theorem digits : Digits := by
  intro m t q c hm ht ho hc hct
  have := Fact.mk ht
  have hqm : (q : ZMod t) ^ m = 1 := ho ▸ pow_orderOf_eq_one _
  have hq0 : (q : ZMod t) ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hqm; exact zero_ne_one hqm
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp at hq0
    · simp at ho; omega
    · omega
  have hc0 : (c : ZMod t) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd hc ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have hqm1 : 1 < q ^ m := Nat.one_lt_pow (by omega) hq2
  have hdvd : t ∣ q ^ m - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hqm1.le]; push_cast; rw [hqm]; simp
  have cast : ∀ j, (res t q c j : ZMod t) = c * q ^ j := fun j => by simp [res]
  have lt : ∀ j, res t q c j < t := fun j => Nat.mod_lt _ ht.pos
  have pos : ∀ j, 1 ≤ res t q c j := fun j => Nat.pos_of_ne_zero fun h => by
    have := cast j
    rw [h] at this
    exact mul_ne_zero hc0 (pow_ne_zero j hq0) (by simpa using this.symm)
  have inj : ∀ j j', res t q c j = res t q c j' ↔ j ≡ j' [MOD m] := by
    intro j j'
    have hf : IsOfFinOrder (q : ZMod t) := orderOf_pos_iff.1 (by omega)
    rw [← ho, ← hf.pow_eq_pow_iff_modEq, ← mul_right_inj' hc0, ← cast, ← cast,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt j), Nat.mod_eq_of_lt (lt j')]
  have per : ∀ j, res t q c (j + m) = res t q c j := fun j => (inj _ _).2 (by simp [Nat.ModEq])
  obtain ⟨e, he⟩ := hdvd
  have tpos := ht.pos
  have he' : (q ^ m - 1) / t = e := by rw [he, Nat.mul_div_cancel_left _ tpos]
  have tq : (0 : ℚ) < t := by exact_mod_cast tpos
  refine ⟨⟨e, he⟩, fun j => ?_, fun j j' hj => ?_⟩
  · have it := digit_sum_add_res_eq_pow_mul_res t q c j m
    rw [per] at it
    have s : res t q c j * e = ∑ i ∈ range m, expansionDigit t q c (j + (m - 1 - i)) * q ^ i := by
      apply Nat.eq_of_mul_eq_mul_left tpos
      have : q ^ m = t * e + 1 := by omega
      rw [this] at it
      nlinarith
    refine ⟨pos j, by have := lt j; omega, per j, expansionDigit_step t q c j, ?_, ?_, he' ▸ s, ?_⟩
    · have : expansionDigit t q c j < q := by
        rw [expansionDigit, Nat.div_lt_iff_lt_mul tpos]
        exact Nat.mul_lt_mul_of_pos_left (lt j) (by omega)
      omega
    · rw [he', he, res, ← Nat.mul_mod_mul_right]; congr 1; ring
    · rw [← s]
      have : (q : ℚ) ^ m = t * e + 1 := by exact_mod_cast (by omega : q ^ m = t * e + 1)
      have e0 : (e : ℚ) ≠ 0 := by
        have : e ≠ 0 := fun h => by rw [h] at he; omega
        exact_mod_cast this
      rw [this]; push_cast
      have : (1 : ℚ) - (t * e + 1) = -(t * e) := by ring
      rw [this]; field_simp
  · have hne : res t q c j ≠ res t q c j' := fun h => hj ((inj _ _).1 h)
    have key : ∀ a b, res t q c a < res t q c b →
        (q : ℚ) / t - 1 < (expansionDigit t q c b : ℚ) - expansionDigit t q c a ∧
        (expansionDigit t q c b : ℚ) - expansionDigit t q c a < q - 2 * q / t + 1 ∧
        0 ≤ (expansionDigit t q c b : ℚ) - expansionDigit t q c a := by
      intro a b hab
      have sa : (t : ℚ) * expansionDigit t q c a + res t q c (a + 1) = q * res t q c a := by
        exact_mod_cast expansionDigit_step t q c a
      have sb : (t : ℚ) * expansionDigit t q c b + res t q c (b + 1) = q * res t q c b := by
        exact_mod_cast expansionDigit_step t q c b
      have h1 : (res t q c a : ℚ) + 1 ≤ res t q c b := by exact_mod_cast hab
      have p : ∀ j, (1 : ℚ) ≤ res t q c j := fun j => by exact_mod_cast pos j
      have l : ∀ j, (res t q c j : ℚ) + 1 ≤ t := fun j => by exact_mod_cast lt j
      have q0 : (0 : ℚ) ≤ q := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ tq]
        nlinarith [p (a + 1), l (b + 1), mul_le_mul_of_nonneg_left h1 q0]
      · have : 2 * (q : ℚ) / t < q + 1 - ((expansionDigit t q c b : ℚ) - expansionDigit t q c a) := by
          rw [div_lt_iff₀ tq]
          nlinarith [l (a + 1), p (b + 1), mul_le_mul_of_nonneg_left (l b) q0,
            mul_le_mul_of_nonneg_left (p a) q0]
        linarith
      · have : expansionDigit t q c a ≤ expansionDigit t q c b :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hab.le)
        exact sub_nonneg.2 (by exact_mod_cast this)
    have qt : (0 : ℚ) ≤ q / t := by positivity
    have e2 : 2 * (q : ℚ) / t = 2 * (q / t) := by ring
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, b, c⟩ := key _ _ h
      rw [abs_sub_comm, abs_of_nonneg c]
      exact ⟨hne, a, b, by linarith, by linarith⟩
    · obtain ⟨a, b, c⟩ := key _ _ h
      rw [abs_of_nonneg c]
      exact ⟨hne, a, b, by linarith, by linarith⟩

end DirichletSeriesPositivity
end
section
open Finset
namespace DirichletSeriesPositivity
universe u

theorem zpow_invariant {R : Type u} {β : Type*} (ω : Equiv.Perm R) (f : R → R → β)
    (h : ∀ a b, f (ω a) (ω b) = f a b) (n : ℤ) : ∀ a b, f ((ω ^ n) a) ((ω ^ n) b) = f a b := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => intro a b; rw [zpow_add_one]; simp only [Equiv.Perm.mul_apply]; rw [ih, h]
  | pred n ih =>
    intro a b; rw [zpow_sub_one]; simp only [Equiv.Perm.mul_apply]
    rw [ih, ← h]; simp

noncomputable def bkM {R : Type u} (ω : Equiv.Perm R) (N : R → R →₀ ℕ) : R × Bool → R × Bool →₀ ℕ
  | (a, false) => (N a).mapDomain fun b => (b, true)
  | (a, true) => (N a).mapDomain fun b => (ω.symm b, false)

theorem blockMatrix_false_true {R : Type u} (ω : Equiv.Perm R) (N : R → R →₀ ℕ) (a b : R) :
    bkM ω N (a, false) (b, true) = N a b :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.ext_iff.1 h).1) _ _
theorem blockMatrix_true_false {R : Type u} (ω : Equiv.Perm R) (N : R → R →₀ ℕ) (a b : R) :
    bkM ω N (a, true) (b, false) = N a (ω b) := by
  have := Finsupp.mapDomain_apply_of_injective (f := fun b => (ω.symm b, false))
    (fun _ _ h => ω.symm.injective (Prod.ext_iff.1 h).1) (N a) (ω b)
  simpa [bkM] using this
theorem blockMatrix_same {R : Type u} (ω : Equiv.Perm R) (N : R → R →₀ ℕ) (a b : R) (e : Bool) :
    bkM ω N (a, e) (b, e) = 0 := by
  cases e <;> exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem graphBookkeeping : GraphBookkeeping.{u} := by
  intro R ω N d h hd hs
  have hN : ∀ a b, N (ω a) (ω b) = N a b := fun a b => by rw [← h b, ← h a]
  have hNz := zpow_invariant ω (fun a b => N a b) hN
  have hdz : ∀ (n : ℤ) a, d ((ω ^ n) a) = d a := fun n a =>
    zpow_invariant ω (fun a _ => d a) (fun a _ => hd a) n a a
  refine ⟨R × Bool, fun x => ((ω ^ (-(x.2 / 2))) x.1, decide (x.2 % 2 = 1)), bkM ω N,
    fun x => d x.1, fun x => if x.2 then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, _ | _⟩
    · exact ⟨(a, 0), by simp⟩
    · exact ⟨(a, 1), by simp⟩
  · rintro ⟨a, k⟩ ⟨b, l⟩
    simp only [Prod.mk.injEq, decide_eq_decide]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨l / 2 - k / 2, ?_, by omega⟩
      rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    · rintro ⟨n, rfl, rfl⟩
      refine ⟨?_, by omega⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; omega
  · intro a b k
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · have e1 : (k + 1) / 2 = k / 2 := by omega
      have e2 : (k + 1) % 2 = 1 := by omega
      simp only [e1, e2, hk]
      exact (blockMatrix_false_true ω N _ _).trans (hNz _ a b)
    · have e1 : -((k + 1) / 2) = -(k / 2) - 1 := by omega
      have e2 : (k + 1) % 2 = 0 := by omega
      simp only [e1, e2, hk]
      refine (blockMatrix_true_false ω N _ _).trans ?_
      rw [← hNz (-(k / 2)) a b, ← Equiv.Perm.mul_apply ω, ← zpow_one_add]
      congr 3; omega
  · rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩
    · rw [blockMatrix_same, blockMatrix_same]
    · rw [blockMatrix_false_true, blockMatrix_true_false, h]
    · rw [blockMatrix_false_true, blockMatrix_true_false, ← h]
    · rw [blockMatrix_same, blockMatrix_same]
  · intro a k
    refine ⟨?_, hdz _ _⟩
    rw [← ZMod.intCast_mod k 2]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  · rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;> simp [blockMatrix_same]
  · rintro ⟨a, _ | _⟩
    · rw [bkM, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; exact hs a
    · rw [bkM, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), ← hs a]
      refine Finsupp.sum_congr fun b _ => ?_
      simp only [← hd (ω.symm b)]; simp

end DirichletSeriesPositivity
end
section
open Finset
namespace DirichletSeriesPositivity
universe u
variable {R : Type u}

theorem core_rank (s t : Finset R) (N : R → R → ℤ) (d u w : R → ℤ) (hN : ∀ i j, 0 ≤ N i j)
    (hd : ∀ i, 0 < d i)
    (h1 : ∀ i ∈ s, u i ≠ 0 → ∑ j ∈ t, N i j * d j = 2 * d i)
    (h2 : ∀ j ∈ t, w j ≠ 0 → ∑ i ∈ s, N i j * d i = 2 * d j)
    (hQ : ∑ i ∈ s, u i ^ 2 + ∑ j ∈ t, w j ^ 2 - ∑ i ∈ s, ∑ j ∈ t, u i * N i j * w j ≤ 0) :
    ∑ i ∈ s, u i * d i = ∑ j ∈ t, w j * d j := by
  have hd' : ∀ i, (0 : ℚ) < d i := fun i => by exact_mod_cast hd i
  have h1' : ∀ i ∈ s, (u i : ℚ) * ∑ j ∈ t, (N i j : ℚ) * d j = u i * (2 * d i) := by
    intro i hi
    by_cases h : u i = 0
    · simp [h]
    · congr 1; exact_mod_cast h1 i hi h
  have h2' : ∀ j ∈ t, (w j : ℚ) * ∑ i ∈ s, (N i j : ℚ) * d i = w j * (2 * d j) := by
    intro i hi
    by_cases h : w i = 0
    · simp [h]
    · congr 1; exact_mod_cast h2 i hi h
  have key : ∑ i ∈ s, ∑ j ∈ t, (N i j : ℚ) * (u i * d j - w j * d i) ^ 2 / (2 * d i * d j)
      = ∑ i ∈ s, (u i : ℚ) ^ 2 + ∑ j ∈ t, (w j : ℚ) ^ 2
        - ∑ i ∈ s, ∑ j ∈ t, (u i : ℚ) * N i j * w j := by
    have e1 : ∑ i ∈ s, (u i : ℚ) ^ 2
        = ∑ i ∈ s, ∑ j ∈ t, (u i : ℚ) * (N i j * d j) * u i / (2 * d i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_div, ← sum_mul, ← mul_sum, h1' i hi]
      have := (hd' i).ne'
      field_simp
    have e2 : ∑ j ∈ t, (w j : ℚ) ^ 2
        = ∑ i ∈ s, ∑ j ∈ t, (w j : ℚ) * (N i j * d i) * w j / (2 * d j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_div, ← sum_mul, ← mul_sum, h2' i hi]
      have := (hd' i).ne'
      field_simp
    rw [e1, e2, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := (hd' i).ne'
    have := (hd' j).ne'
    field_simp
    ring
  have nn : ∀ i j, 0 ≤ (N i j : ℚ) * (u i * d j - w j * d i) ^ 2 / (2 * d i * d j) := by
    intro i j
    have := hd' i
    have := hd' j
    have : (0 : ℚ) ≤ N i j := by exact_mod_cast hN i j
    positivity
  have z : ∑ i ∈ s, ∑ j ∈ t, (N i j : ℚ) * (u i * d j - w j * d i) ^ 2 / (2 * d i * d j) = 0 := by
    apply le_antisymm
    · rw [key]; exact_mod_cast hQ
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
  have z' : ∀ i ∈ s, ∀ j ∈ t, (u i : ℚ) * (N i j * d j) = w j * (N i j * d i) := by
    intro i hi j hj
    have a := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => nn i j).1 z i hi
    have b := (sum_eq_zero_iff_of_nonneg fun j _ => nn i j).1 a j hj
    have := hd' i
    have := hd' j
    rw [div_eq_zero_iff] at b
    rcases b with b | b
    · rcases mul_eq_zero.1 b with b | b
      · simp [b]
      · have := pow_eq_zero_iff (two_ne_zero) |>.1 b
        linear_combination (N i j : ℚ) * this
    · exact absurd b (by positivity)
  have : ∑ i ∈ s, (u i : ℚ) * (2 * d i) = ∑ j ∈ t, (w j : ℚ) * (2 * d j) := by
    rw [← sum_congr rfl h1', ← sum_congr rfl h2']
    simp_rw [mul_sum]
    rw [sum_comm (s := t)]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => z' i hi j hj
  have h3 : ∑ i ∈ s, (u i : ℚ) * d i = ∑ j ∈ t, (w j : ℚ) * d j := by
    have a : ∑ i ∈ s, (u i : ℚ) * (2 * d i) = 2 * ∑ i ∈ s, (u i : ℚ) * d i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have b : ∑ i ∈ t, (w i : ℚ) * (2 * d i) = 2 * ∑ i ∈ t, (w i : ℚ) * d i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    linarith
  exact_mod_cast h3

theorem core_nonneg (s t : Finset R) (N : R → R → ℤ) (d u w : R → ℤ) (hN : ∀ i j, 0 ≤ N i j)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (h1 : ∀ i ∈ s, u i ≠ 0 → ∑ j ∈ t, N i j * d j = 2 * d i)
    (h2 : ∀ j ∈ t, w j ≠ 0 → ∑ i ∈ s, N i j * d i = 2 * d j)
    (hQ : ∑ i ∈ s, u i ^ 2 + ∑ j ∈ t, w j ^ 2 - ∑ i ∈ s, ∑ j ∈ t, u i * N i j * w j = 1)
    (hr : ∑ i ∈ s, u i * d i < ∑ j ∈ t, w j * d j) : ∀ j ∈ t, 0 ≤ w j := by
  by_contra hneg
  push Not at hneg
  obtain ⟨j0, hj0, hw0⟩ := hneg
  have := core_rank s t N d u (fun j => max (w j) 0) hN hd h1
    (fun j hj h => h2 j hj (fun h0 => h (by simp [h0]))) (by
      have a : ∑ j ∈ t, max (w j) 0 ^ 2 < ∑ j ∈ t, w j ^ 2 := by
        refine sum_lt_sum (fun j _ => ?_) ⟨j0, hj0, ?_⟩
        · rcases le_total (w j) 0 with h | h
          · rw [max_eq_right h]; nlinarith [sq_nonneg (w j)]
          · rw [max_eq_left h]
        · rw [max_eq_right hw0.le]; nlinarith
      have b : ∑ i ∈ s, ∑ j ∈ t, u i * N i j * w j
          ≤ ∑ i ∈ s, ∑ j ∈ t, u i * N i j * max (w j) 0 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (hu i) (hN i j))
      omega)
  have b : ∑ j ∈ t, w j * d j ≤ ∑ j ∈ t, max (w j) 0 * d j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hd j).le
  omega

end DirichletSeriesPositivity
end
section
open Finset
namespace DirichletSeriesPositivity
universe u
variable {R : Type u}

noncomputable def opA (N : R → R →₀ ℕ) : (R →₀ ℤ) →ₗ[ℤ] (R →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun i => (N i).mapRange (Nat.cast : ℕ → ℤ) (by simp)
noncomputable def ip : (R →₀ ℤ) →ₗ[ℤ] (R →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun i => Finsupp.lapply i
noncomputable def rk (d : R → ℕ) : (R →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun i => (d i : ℤ)
noncomputable def opT (ω : R ≃ R) : (R →₀ ℤ) →ₗ[ℤ] (R →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ ω

theorem innerProduct_single (i : R) (a : ℤ) (w : R →₀ ℤ) : ip (Finsupp.single i a) w = a * w i := by
  simp [ip]
theorem innerProduct_eq_sum (u w : R →₀ ℤ) (s : Finset R) (hs : u.support ⊆ s) :
    ip u w = ∑ i ∈ s, u i * w i := by
  simp only [ip, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply]
  refine (sum_subset hs fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]).trans ?_
  simp
theorem innerProduct_comm₂ (u w : R →₀ ℤ) : ip u w = ip w u := by
  classical
  rw [innerProduct_eq_sum u w _ (subset_union_left (s₂ := w.support)),
    innerProduct_eq_sum w u _ (subset_union_right (s₁ := u.support))]
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem rk_sum (d : R → ℕ) (u : R →₀ ℤ) (s : Finset R) (hs : u.support ⊆ s) :
    rk d u = ∑ i ∈ s, u i * d i := by
  simp only [rk, Finsupp.linearCombination_apply, Finsupp.sum]
  exact (sum_subset hs fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi])
theorem matrixOperator_apply (N : R → R →₀ ℕ) (u : R →₀ ℤ) (j : R) :
    opA N u j = u.sum fun i c => c * N i j := by
  simp [opA, Finsupp.linearCombination_apply, Finsupp.sum]
theorem matrixOperator_single (N : R → R →₀ ℕ) (i j : R) (a : ℤ) :
    opA N (Finsupp.single i a) j = a * N i j := by
  simp [opA]
theorem permOperator_single (ω : R ≃ R) (i : R) (a : ℤ) :
    opT ω (Finsupp.single i a) = Finsupp.single (ω i) a := by simp [opT]
theorem permOperator_apply (ω : R ≃ R) (u : R →₀ ℤ) (i : R) : opT ω u (ω i) = u i := by
  simp [opT, Finsupp.mapDomain_apply_of_injective ω.injective]

theorem innerProduct_matrixOperator_adjoint (ω : R ≃ R) (N : R → R →₀ ℕ) (h : ∀ ρ ρ', N ρ ρ' = N ρ' (ω ρ)) (u w : R →₀ ℤ) :
    ip (opA N u) w = ip (opT ω u) (opA N w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i a =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single j b =>
      rw [innerProduct_comm₂, innerProduct_single, permOperator_single, innerProduct_single, matrixOperator_single, matrixOperator_single, h i j]; ring
theorem ip_opT (ω : R ≃ R) (u w : R →₀ ℤ) : ip (opT ω u) (opT ω w) = ip u w := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i a => rw [permOperator_single, innerProduct_single, innerProduct_single, permOperator_apply]
theorem rk_T (ω : R ≃ R) (d : R → ℕ) (hd : ∀ ρ, d (ω ρ) = d ρ) (u : R →₀ ℤ) :
    rk d (opT ω u) = rk d u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i a => rw [permOperator_single]; simp [rk, hd]
theorem row_sum (N : R → R →₀ ℕ) (d : R → ℕ)
    (hs : ∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) (i : R) (t : Finset R)
    (ht : (N i).support ⊆ t) : ∑ j ∈ t, (N i j : ℤ) * d j = 2 * d i := by
  have := hs i
  rw [Finsupp.sum_of_support_subset _ ht _ (by simp)] at this
  exact_mod_cast this
theorem rk_A (N : R → R →₀ ℕ) (d : R → ℕ)
    (hs : ∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) (u : R →₀ ℤ) :
    rk d (opA N u) = 2 * rk d u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; ring
  | single i a =>
    rw [rk_sum d _ (N i).support (fun j hj => by
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro h; apply hj; simp [matrixOperator_single, h])]
    simp only [matrixOperator_single, mul_assoc, ← mul_sum, row_sum N d hs i _ subset_rfl]
    simp [rk]; ring

theorem step_nonneg (ω : R ≃ R) (N : R → R →₀ ℕ) (d : R → ℕ)
    (h : ∀ ρ ρ', N ρ ρ' = N ρ' (ω ρ)) (hp : ∀ ρ, 0 < d ρ) (hd : ∀ ρ, d (ω ρ) = d ρ)
    (hs : ∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) (u w : R →₀ ℤ) (hu : ∀ i, 0 ≤ u i)
    (hQ : ip u u + ip w w - ip (opA N u) w = 1) (hr : rk d u < rk d w) (j : R) : 0 ≤ w j := by
  classical
  set s := u.support ∪ w.support.biUnion fun j => (N j).support.image ω.symm with hs'
  set t := w.support ∪ u.support.biUnion fun i => (N i).support with ht'
  have us : u.support ⊆ s := subset_union_left
  have wt : w.support ⊆ t := subset_union_left
  by_cases hj : w j = 0
  · exact hj.ge
  refine core_nonneg s t (fun i j => N i j) (fun i => d i) u w (by simp) (by simpa using hp) hu
    (fun i _ hi => row_sum N d hs i t fun j hj => ?_) (fun j _ hj => ?_) ?_ ?_ j
    (wt (Finsupp.mem_support_iff.2 hj))
  · exact mem_union_right _ (mem_biUnion.2 ⟨i, Finsupp.mem_support_iff.2 hi, hj⟩)
  · rw [← row_sum N d hs j (s.map ω.toEmbedding) fun i hi => ?_, sum_map]
    · exact sum_congr rfl fun i _ => by simp [h i j, hd]
    · refine mem_map.2 ⟨ω.symm i, mem_union_right _ (mem_biUnion.2
        ⟨j, Finsupp.mem_support_iff.2 hj, mem_image_of_mem _ hi⟩), by simp⟩
  · rw [← hQ, innerProduct_eq_sum u u s us, innerProduct_eq_sum w w t wt, innerProduct_comm₂, innerProduct_eq_sum w _ t wt, sum_comm]
    simp only [sq]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [matrixOperator_apply, Finsupp.sum_of_support_subset _ us _ (by simp), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · rwa [← rk_sum d u s us, ← rk_sum d w t wt]

theorem twisted (ω : R ≃ R) (N : R → R →₀ ℕ) (d : R → ℕ) (o : R)
    (h : ∀ ρ ρ', N ρ ρ' = N ρ' (ω ρ)) (hp : ∀ ρ, 0 < d ρ) (hd : ∀ ρ, d (ω ρ) = d ρ)
    (hs : ∀ ρ, (N ρ).sum (fun ρ' n => n * d ρ') = 2 * d ρ) (ho : d o = 1) (W : ℕ → R →₀ ℤ)
    (h0 : W 0 = Finsupp.single o 1) (h1 : W 1 = opA N (W 0))
    (h2 : ∀ k, W (k + 2) = opA N (W (k + 1)) - opT ω (W k)) (k : ℕ) :
    (∀ j, 0 ≤ W k j) ∧ rk d (W k) = k + 1 := by
  have r : ∀ k, rk d (W k) = k + 1 ∧ rk d (W (k + 1)) = k + 2 := by
    intro k
    induction k with
    | zero =>
      have : rk d (W 0) = 1 := by simp [h0, rk, ho]
      simp [h1, rk_A N d hs, this]
    | succ k ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [h2, map_sub, rk_A N d hs, rk_T ω d hd, ih.1, ih.2]; push_cast; ring
  have Q : ∀ k, ip (W k) (W k) + ip (W (k + 1)) (W (k + 1)) - ip (opA N (W k)) (W (k + 1)) = 1 := by
    intro k
    induction k with
    | zero => rw [← h1, h0, innerProduct_single]; simp
    | succ k ih =>
      have e : opA N (W (k + 1)) = W (k + 2) + opT ω (W k) := by rw [h2]; abel
      rw [innerProduct_matrixOperator_adjoint ω N h, e, map_add, ip_opT] at ih
      rw [e, map_add, LinearMap.add_apply]
      linarith
  refine ⟨?_, (r k).1⟩
  induction k with
  | zero => intro j; rw [h0]; exact Finsupp.single_nonneg.2 zero_le_one j
  | succ k ih => exact step_nonneg ω N d h hp hd hs _ _ ih (Q k) (by rw [(r k).1, (r k).2]; omega)

theorem symPowerGraph : SymPowerGraph.{u} := by
  intro X N d o V h hp hs ho h0 h1 h2 k
  have := twisted (Equiv.refl X) N d o h hp (fun _ => rfl) hs ho V h0
    (by ext j; rw [h1, matrixOperator_apply])
    (fun k => by
      ext j
      rw [h2, Finsupp.sub_apply, matrixOperator_apply]
      congr 1
      exact (permOperator_apply (Equiv.refl X) _ j).symm) k
  exact ⟨this.1, by rw [← this.2, rk_sum d _ _ subset_rfl]; rfl⟩

noncomputable def threeTermRecurrenceSeq (ω : R ≃ R) (N : R → R →₀ ℕ) (o : R) : ℕ → R →₀ ℤ
  | 0 => Finsupp.single o 1
  | 1 => opA N (Finsupp.single o 1)
  | k + 2 => opA N (threeTermRecurrenceSeq ω N o (k + 1)) - opT ω (threeTermRecurrenceSeq ω N o k)

theorem symPower : SymPower.{u} := by
  intro R ω N d o h hp hd hs ho
  have H := twisted ω N d o h hp hd hs ho (threeTermRecurrenceSeq ω N o) rfl rfl (fun _ => rfl)
  let V : ℕ → R →₀ ℕ := fun k => (threeTermRecurrenceSeq ω N o k).mapRange Int.toNat rfl
  have hV : ∀ k j, (V k j : ℤ) = threeTermRecurrenceSeq ω N o k j := fun k j => Int.toNat_of_nonneg ((H k).1 j)
  have hsup : ∀ k, (V k).support ⊆ (threeTermRecurrenceSeq ω N o k).support := fun k => Finsupp.support_mapRange
  refine ⟨V, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · simp [V, threeTermRecurrenceSeq]
  · ext j
    have := hV 1 j
    rw [threeTermRecurrenceSeq, matrixOperator_single] at this
    exact_mod_cast this.trans (one_mul _)
  · ext j
    obtain ⟨j, rfl⟩ := ω.surjective j
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective ω.injective, Finsupp.sum_apply,
      Finsupp.sum_of_support_subset _ (hsup _) _ (by simp)]
    zify
    rw [hV, hV, threeTermRecurrenceSeq, Finsupp.sub_apply, permOperator_apply, sub_add_cancel, matrixOperator_apply, Finsupp.sum]
    exact sum_congr rfl fun i _ => by simp [hV]
  · rw [Finsupp.sum_of_support_subset _ (hsup _) _ (by simp)]
    zify
    rw [← (H k).2, rk_sum d _ _ subset_rfl]
    exact sum_congr rfl fun i _ => by simp [hV]

end DirichletSeriesPositivity
end
section
namespace DirichletSeriesPositivity
universe u

theorem main_symPower : SymPower.{u} := symPower
theorem main_symPowerGraph : SymPowerGraph.{u} := symPowerGraph
theorem main_graphBookkeeping : GraphBookkeeping.{u} := graphBookkeeping
theorem main_powerBounds : PowerBounds := powerBounds
theorem main_deltaConst : DeltaConst := deltaConst
theorem main_traceLower3 : TraceLowerBoundRankLeThree := traceLower3
theorem main_traceLower5 : TraceLowerBoundRankLeFive := traceLower5
theorem main_placesNF : NumberFieldPlacesAdmissible := placesNF
theorem main_placesQ : RationalPlacesAdmissible := placesQ
theorem main_prop107a3 : ExponentVanishingRankLeThree := prop107a3
theorem main_prop107a : ExponentVanishingRankLeFive := prop107a
theorem main_arith107c : RealPartZeroOfImaginaryTranslate := arith107c
theorem main_arith107d : ZeroOfMultiplesBounded := arith107d
theorem main_arith108 : MaximalMultipleBelowHalf := arith108
theorem main_landauExp : LandauExp := landauExp
theorem main_lemma101 : RankinSelbergConvergenceCriterion := lemma101
theorem main_lemma102 : RealGammaDivisorRigidity := lemma102
theorem main_digits : Digits := digits
theorem main_weights : Weights := weights
theorem main_weightSubst : WeightSubst := weightSubst

end DirichletSeriesPositivity

end
