import Gln.GaussianModel.FiniteCovers.Probes.Jets
import Gln.GaussianModel.Foundations.Flag.Finite

noncomputable section
namespace FiniteCoverTheory.Probes.Layers
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set

theorem sum_blocks {c e : ℕ → ℝ} {n j : ℕ} {A : ℝ} (a : Antitone c) (z : c n ≤ 0) (pe : 0 ≤ e 0) (pn : 0 < n) (pj : 0 < j)
    (h : ∀ i ∈ Finset.range n, c i + j * e i ≤ c (j + i) + j * A) : c 0 + ∑ i ∈ .range n, e i ≤ (n + j) * A := by
  have s := Finset.sum_range_add c j n; rw [add_comm j, Finset.sum_range_add] at s
  have first := Finset.sum_le_sum fun i (m : i ∈ Finset.range j) => a (Finset.mem_range.1 m).le
  have last := Finset.sum_nonpos fun i (_ : i ∈ Finset.range j) => (a (n.le_add_right i)).trans z
  have all := Finset.sum_le_sum h; have zero := h 0 (by simpa)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero] at all first zero
  refine le_of_mul_le_mul_left (a := (j : ℝ)) ?_ (mod_cast pj)
  linear_combination all + first + last - s + (j : ℝ) * zero + (j : ℝ) ^ 2 * pe

theorem sum_layers {c e : ℝ → ℝ} {h u η a μ : ℝ} (pη : 0 < η) (small : η ≤ 1 / 4) (pu : 0 < u) (thin : u ≤ η ^ 2 * h) (ha : a = (1 + η) * u) (pμ : 0 ≤ μ)
    (anti : ∀ x y, 0 ≤ x → x ≤ y → c y ≤ c x) (zero : c h ≤ 0) (pe : ∀ x, 0 ≤ e x)
    (step : ∀ x y z, 0 ≤ x → a ≤ y → y ≤ h → x + y + u < 2 * h → (1 + 2 * η) * (y + u) < z →
      c x + (y - u) * (e x - (a - u) * μ) ≤ c (x + y) + z * (u * μ)) :
    c 0 + u * ∑ i ∈ .range ⌈h / a⌉₊, (e (i * a) + η * (u * μ)) ≤ ((1 + 13 * η) * h - u) * (u * μ) := by
  have ph := pos_of_mul_pos_right (pu.trans_le thin) (sq_nonneg η); have pa : 0 < a := by rw [ha]; positivity
  have uh : 4 * u ≤ η * h := by linear_combination 4 * thin + 4 * η * h * small
  have ηh := mul_le_mul_of_nonneg_right small ph.le; have ηu := mul_le_mul_of_nonneg_right small pu.le
  have n₁ := (div_le_iff₀ pa).1 (Nat.le_ceil (h / a))
  have n₂ : ⌈h / a⌉₊ * a < h + a := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) pa).trans_eq (by field_simp)
  have pn : 0 < ⌈h / a⌉₊ := by positivity
  generalize ⌈h / a⌉₊ = n at *
  have nu : n * u ≤ h := le_of_mul_le_mul_left (a := 1 + η) (by rw [ha] at n₂; linarith) (by positivity)
  obtain ⟨j, pj, j₁, j₂⟩ : ∃ j : ℕ, 0 < j ∧ 1 ≤ j * η ∧ j * η ≤ 5 / 4 := ⟨⌈1 / η⌉₊, by positivity, (div_le_iff₀ pη).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have ju : j * u ≤ 5 / 4 * (η * h) := by linear_combination (j : ℝ) * thin + η * h * j₂
  have ja : j * a ≤ 5 / 4 * (j * u) := by linear_combination (j : ℝ) * (ha + ηu)
  have aj : j * u + u ≤ j * a := by linear_combination u * j₁ - (j : ℝ) * ha
  have sum := sum_blocks (c := fun i => c (i * a)) (e := fun i => u * e (i * a)) (A := u * (u * μ) * (1 + 8 * η))
    (fun i k l => anti _ _ (by positivity) (by gcongr)) ((anti _ _ ph.le n₁).trans zero) (mul_nonneg pu.le (pe _)) pn pj fun i m => by
      have ia := mul_le_mul_of_nonneg_right (show (i + 1 : ℝ) ≤ n from mod_cast Finset.mem_range.1 m) pa.le
      have k := step (i * a) (j * a) ((1 + 6 * η) * (j * u)) (by positivity) (le_mul_of_one_le_left pa.le (mod_cast pj)) (by linarith) (by linarith) (by
        grw [show j * a + u ≤ (1 + 2 * η) * (j * u) by linear_combination u * j₁ + (j : ℝ) * ha, ← mul_assoc]
        exact mul_lt_mul_of_pos_right (by linear_combination 4 * η * small + pη) (by positivity))
      have := pe (i * a); have slack : 0 ≤ 3 / 4 * (j * u) + u := by positivity
      rw [show a - u = η * u by linarith] at k; rw [Nat.cast_add, add_comm (j : ℝ), add_mul]
      linear_combination k + e (i * a) * aj + η * u * μ * (ja + slack)
  rw [← Finset.mul_sum, Nat.cast_zero, zero_mul] at sum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination sum + u * μ * ((1 + 9 * η) * nu + (1 + 8 * η) * ju + uh / 4 + 10 * η * h * small)

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {b : ℝ}

theorem exists_net (top : rk (⊤ : α) = 1) (y : GaussianFoundations.Flag α) {N : ℝ} (p : 0 < N) :
    ∃ S : Finset ℝ, S.card ≤ N + 1 ∧ ∀ t, ∃ s ∈ S, dist (y t) (y s) ≤ N⁻¹ := by
  let f (t) := ⌊N * rk (y t)⌋₊
  refine ⟨(Finset.range (⌊N⌋₊ + 1)).image f.invFun, ?_, fun t => ⟨f.invFun (f t), Finset.mem_image_of_mem _ ?_, ?_⟩⟩
  · grw [Finset.card_image_le]; simpa using Nat.floor_le p.le
  · exact Finset.mem_range_succ_iff.2 (Nat.floor_mono (mul_le_of_le_one_right p.le (top ▸ rk_mono le_top)))
  have near {s t} (l : s ≤ t) (e : f s = f t) : dist (y t) (y s) ≤ N⁻¹ := by
    have : (⌊N * rk (y s)⌋₊ : ℝ) = ⌊N * rk (y t)⌋₊ := congrArg _ e
    rw [GaussianFoundations.dist_of_le (y.antitone l), ← one_div, le_div_iff₀ p]
    linarith [Nat.lt_floor_add_one (N * rk (y s)), Nat.floor_le (mul_nonneg p.le (rk_nonneg (y t)))]
  have e : f (f.invFun (f t)) = f t := Function.invFun_eq ⟨t, rfl⟩
  exact (le_total _ _).elim (near · e) fun l => (dist_comm ..).trans_le (near l e.symm)

theorem integral_inf {y : GaussianFoundations.Flag α} (h : y.LawSupportedIn (Icc (-b) b)) (p : 0 ≤ b) (X : α) :
    Integrates ((Ioc (-b) b).indicator fun s => rk (y s ⊓ X)) (y.meanOn X + b * rk X) := by
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 h
  have c : Integrates ((Ioc (-b) 0).indicator fun _ => rk X) (b * rk X) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp [p]⟩
  refine ((y.integrates_meanOn X).add c).congr (fun s => ?_) rfl
  have a (l : s ≤ -b) : rk (y s ⊓ X) = rk X := by simp [top_unique (lo.ge.trans (y.antitone l))]
  have z (l : b < s) : rk (y s ⊓ X) = 0 := by simp [hi s l]
  simp only [indicator_apply, mem_Ioc]; grind

theorem integral_meanOn (y : GaussianFoundations.Flag α) {z : GaussianFoundations.Flag α} (h : z.LawSupportedIn (Icc (-b) b)) (p : 0 ≤ b) :
    Integrates ((Ioc (-b) b).indicator fun t => y.meanOn (z t)) (pair y z + b * y.mean) := by
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 h
  have c : Integrates ((Ioc (-b) 0).indicator fun _ => y.mean) (b * y.mean) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp [p]⟩
  refine ((y.integrates_pair z).add c).congr (fun s => ?_) rfl
  have a (l : s ≤ -b) : y.meanOn (z s) = y.mean := by simp [top_unique (lo.ge.trans (z.antitone l))]
  have z (l : b < s) : y.meanOn (z s) = 0 := by simp [hi s l]
  simp only [indicator_apply, mem_Ioc]; grind

def Grows (e : ℝ) (X X' : α) (Y Y' : β) : Prop := rk (X ⊔ X') ≤ rk (Y ⊔ Y') + e ∧ rk (X ⊓ X') ≤ rk (Y ⊓ Y') + e

theorem Grows.near {e e' : ℝ} {X X' A A' : α} {Y Y' B B' : β} (h : Grows e X X' Y Y')
    (l : e + (exc A X + exc Y B) + (exc A' X' + exc Y' B') ≤ e') : Grows e' A A' B B' :=
  ⟨by linarith [h.1, rk_le_rk_add_excess (A ⊔ A') (X ⊔ X'), rk_le_rk_add_excess (Y ⊔ Y') (B ⊔ B'), excess_sup_sup A A' X X', excess_sup_sup Y Y' B B'],
    by linarith [h.2, rk_le_rk_add_excess (A ⊓ A') (X ⊓ X'), rk_le_rk_add_excess (Y ⊓ Y') (B ⊓ B'), excess_inf_inf A A' X X', excess_inf_inf Y Y' B B']⟩

theorem abs_pair_sub_le {x x' : GaussianFoundations.Flag α} {y y' : GaussianFoundations.Flag β} (top : rk (⊤ : α) = rk (⊤ : β)) (p : 0 ≤ b) (sx : x.LawSupportedIn (Icc (-b) b))
    (sx' : x'.LawSupportedIn (Icc (-b) b)) (sy : y.LawSupportedIn (Icc (-b) b)) (sy' : y'.LawSupportedIn (Icc (-b) b)) {f g : ℝ → ℝ} {e u v : ℝ}
    (i : Integrates f u) (j : Integrates g v) (pf : ∀ s, 0 ≤ f s) (pg : ∀ t, 0 ≤ g t) (h : ∀ s t, Grows (e + f s + g t) (x s) (x' t) (y s) (y' t)) :
    |pair y y' - pair x x'| ≤ b * (y.mean - x.mean + (y'.mean - x'.mean) + 4 * b * e + 2 * (u + v)) := by
  have c (a : ℝ) : Integrates ((Ioc (-b) b).indicator fun _ => a) ((b + b) * a) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp [p]⟩
  have lo (t) := (integral_inf sx p (x' t)).le (((integral_inf sy p (y' t)).add (c (e + g t))).add i) fun s => by
    simp only [indicator_apply]; split <;> linarith [(h s t).2, pf s]
  have hi (t) := ((integral_inf sy p (y' t)).add (integral_inf sx p ⊤)).le
    ((((integral_inf sx p (x' t)).add (integral_inf sy p ⊤)).add (c (rk (y' t) - rk (x' t) + e + g t))).add i) fun s => by
      simp only [indicator_apply, inf_top_eq]; split <;> linarith [(h s t).1, pf s, rk_sup_add_inf (x s) (x' t), rk_sup_add_inf (y s) (y' t)]
  have err := (c (2 * b * e + u)).add (j.mul (2 * b))
  have X := (integral_inf sx' p ⊤).mul b; have Y := (integral_inf sy' p ⊤).mul b
  simp only [inf_top_eq, meanOn_top, top] at X Y hi
  have l₁ := ((integral_meanOn x sx' p).add X).le (((integral_meanOn y sy' p).add Y).add err) fun t => by
    simp only [indicator_apply]; split <;> linarith [lo t, mul_nonneg p (pg t)]
  have l₂ := ((integral_meanOn y sy' p).add X).le ((((integral_meanOn x sx' p).add Y).add (c (y.mean - x.mean))).add err) fun t => by
    simp only [indicator_apply]; split <;> linarith [hi t, mul_nonneg p (pg t)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FiniteCoverTheory.Probes.Layers
