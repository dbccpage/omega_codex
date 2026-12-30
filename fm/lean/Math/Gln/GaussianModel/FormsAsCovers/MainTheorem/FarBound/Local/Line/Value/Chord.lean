import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.CycleMaps

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open Finset Function Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℚ} {e M T : ℝ} {φ : (ι → ℚ) → ℝ}

theorem abs_le_of_ends {g : ℚ → ℝ} {b} (bound : ∀ x ∈ Set.Icc 0 K, |g x| ≤ M) (lo : |g 0| ≤ b) (hi : |g K| ≤ b)
    (h : ∀ x t, 0 ≤ t → t ≤ x → x + t ≤ K → |2 * g x - g (x + t) - g (x - t)| ≤ e) {x} (m : x ∈ Set.Icc 0 K) : |g x| ≤ b + e := by
  suffices ∀ n : ℕ, |g x| ≤ b + e + (M - b - e) / 2 ^ n by
    simpa using ge_of_tendsto' ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add _) this
  intro n
  induction n generalizing x with
  | zero => linarith [bound x m]
  | succ n ih =>
    obtain ⟨u, v⟩ := m
    rw [pow_succ, ← div_div, abs_le]
    obtain l | l := le_total (x + x) K
    · have := abs_le.1 (sub_self x ▸ h x x u le_rfl l)
      constructor <;> linarith [abs_le.1 lo, abs_le.1 (ih ⟨add_nonneg u u, l⟩)]
    have := abs_le.1 (add_sub_cancel x K ▸ h x (K - x) (by linarith) (by linarith) (by simp))
    constructor <;> linarith [abs_le.1 hi, abs_le.1 (@ih (x - (K - x)) ⟨by linarith, by linarith⟩)]

variable (K) in
def vertex (s : ι → Bool) (i : ι) : ℚ := bif s i then K else 0

variable (K T φ) in
def chord (J : Finset ι) (θ : ι → ℚ) : ℝ := ∑ s, φ (vertex K s) * ∏ i, if i ∈ J then (bif s i then -1 else 1) * (T / K) else bif s i then (θ i / K : ℝ) else 1 - θ i / K

theorem chord_update {J : Finset ι} {i} (n : i ∉ J) (θ) (t : ℚ) : chord K T φ J (update θ i t) = chord K T φ J θ - (t - θ i) / K * ∑ s, φ (vertex K s) * ((bif s i then -1 else 1) *
    ∏ i ∈ univ.erase i, if i ∈ J then (bif s i then -1 else 1) * (T / K) else bif s i then (θ i / K : ℝ) else 1 - θ i / K) := by
  rw [chord, chord, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), prod_congr rfl fun _ m => by rw [update_of_ne (ne_of_mem_erase m)], update_self]
  cases s i <;> simp only [n, ite_false, Bool.cond_true, Bool.cond_false] <;> ring

theorem areSlopes_chord : AreSlopes T (chord K T φ) := fun J θ i t n z => by
  rw [chord_update n, sub_sub_cancel, z, chord, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => .symm ?_
  rw [← mul_prod_erase _ _ (mem_univ i), prod_congr rfl fun j m => if_congr (mem_insert.trans (or_iff_right (ne_of_mem_erase m))) rfl rfl, ite_eq_left (mem_insert_self ..)]
  ring

theorem chord_univ (θ) : chord K T φ univ θ = (T / K) ^ Fintype.card ι * ∑ s, (∏ i, bif s i then -1 else 1) * φ (vertex K s) := by
  simp only [chord, mem_univ, ite_true, prod_mul_distrib, prod_const, card_univ, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem abs_chord_le (p : 0 < K) (bound : ∀ θ, (∀ i, θ i ∈ Set.Icc 0 K) → |φ θ| ≤ M) (h : ∀ θ, (∀ i, θ i ∈ Set.Icc 0 K) → ∀ i x t, 0 ≤ t → t ≤ x → x + t ≤ K →
    |2 * φ (update θ i x) - φ (update θ i (x + t)) - φ (update θ i (x - t))| ≤ e) {θ} (m : ∀ i, θ i ∈ Set.Icc 0 K) : |φ θ - chord K T φ ∅ θ| ≤ Fintype.card ι * e := by
  suffices ∀ (J : Finset ι) θ, (∀ i, θ i ∈ Set.Icc 0 K) → (∀ i ∉ J, θ i = 0 ∨ θ i = K) → |φ θ - chord K T φ ∅ θ| ≤ #J * e from this univ θ m (by simp)
  intro J
  induction J using Finset.cons_induction with
  | empty =>
    intro θ _ c
    obtain ⟨s, rfl⟩ : ∃ s, vertex K s = θ := ⟨(θ · = K), funext fun i => by grind [vertex]⟩
    rw [chord, Fintype.sum_eq_single s fun t n => ?_, prod_eq_one fun i _ => by unfold vertex; cases s i <;> simp [p.ne']]; · simp
    obtain ⟨i, n⟩ := ne_iff.1 n
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by rw [vertex, Bool.eq_not_of_ne n]; cases s i <;> simp [p.ne']))
  | cons i J new ih =>
    intro θ m c
    have mem x (k : x ∈ Set.Icc 0 K) j : update θ i x j ∈ Set.Icc 0 K := by grind
    have := abs_le_of_ends (g := fun x => φ (update θ i x) - chord K T φ ∅ (update θ i x)) (e := e) (M := M + ∑ s, |φ (vertex K s)|) (fun x k => ?_)
      (ih _ (mem 0 ⟨le_rfl, p.le⟩) (by grind)) (ih _ (mem K ⟨p.le, le_rfl⟩) (by grind))
      (fun x t u v w => le_of_eq_of_le (by simp only [chord_update (notMem_empty i)]; push_cast; congr 1; ring) (h θ m i x t u v w)) (m i)
    · simpa [add_mul, -cons_eq_insert] using this
    refine (abs_sub ..).trans (add_le_add (bound _ (mem x k)) ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => ?_)))
    rw [abs_mul, abs_prod]
    refine mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (by simp) fun j _ => ?_)
    have : (0 : ℝ) ≤ update θ i x j / K ∧ (update θ i x j / K : ℝ) ≤ 1 := mod_cast And.intro (div_nonneg (mem x k j).1 p.le) (div_le_one_of_le₀ (mem x k j).2 p.le)
    cases s j <;> simp only [notMem_empty, ite_false, Bool.cond_true, Bool.cond_false, abs_le] <;> constructor <;> linarith

end FormsAsCovers.Summit.Far.Line
