import Gln.GaussianModel.AbcAndZeta.Zeta.ExplicitFormula.StepApproximation
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.TruncatedDigitProfiles
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Instability
later_mathlib

open Function Set NumberField ModP ModP.DigitProfile
open scoped Finset NNReal

namespace HeightUpperBound

open Classical in
theorem le_card_far_from_odd {m : ℕ} (x : ℝ) {t : ℝ} (short : t ≤ 1 / 14) (long : 8 / 7 ≤ m * t) :
    m ≤ #{i : Fin m | ∀ e : ℕ, 1 / 2 ≤ |x + i * t - (2 * e + 1)|} * 48 := by
  set J : Finset (Fin m) := {i | ∀ e : ℕ, 1 / 2 ≤ |x + i * t - (2 * e + 1)|}
  have pos : 0 < t := pos_of_mul_pos_right (by linarith) m.cast_nonneg
  let k := ⌊1 / t⌋₊
  have k_le : k * t ≤ 1 := (le_div_iff₀ pos).1 (Nat.floor_le (by positivity))
  have lt_k : 1 < (k + 1) * t := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)
  have same {y y' : ℝ} {e e' : ℕ} (near : |y - (2 * e + 1)| < 1 / 2)
      (near' : |y' - (2 * e' + 1)| < 1 / 2) (close : y' - y ∈ Icc 0 1) : e = e' := by
    have apart : (e : ℝ) < e' + 1 ∧ (e' : ℝ) < e + 1 := by grind
    norm_cast at apart
    omega
  have cover : .range (m - (k + 1)) ⊆ J.biUnion fun j => {j.1, j - k, j - (k + 1)} := by
    intro i mem
    by_contra off
    have near (d) (hd : d = 0 ∨ d = k ∨ d = k + 1) :
        ∃ e : ℕ, |x + (i + d : ℕ) * t - (2 * e + 1)| < 1 / 2 := by
      by_contra! far
      exact off (Finset.mem_biUnion.2 ⟨⟨i + d, by grind⟩, by simpa [J] using far, by grind⟩)
    obtain ⟨e, first⟩ := near 0 (by simp)
    obtain ⟨e', second⟩ := near k (by simp)
    obtain ⟨e'', third⟩ := near (k + 1) (by simp)
    push_cast at first second third
    obtain rfl := same first second ⟨by nlinarith, by linarith⟩
    obtain rfl := same second third ⟨by linarith, by linarith⟩
    grind
  have few : 16 * (k + 1) ≤ 15 * m := by
    rify
    exact le_of_mul_le_mul_right (by linarith) pos
  have count : m - (k + 1) ≤ #J * 3 := by
    simpa using (Finset.card_le_card cover).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_le_three)
  omega

variable {a : ℝ} {h : ℕ}

theorem isSupportedIn_windowStack (pos : 0 < a) (hh : 1 < h) :
    (windowStack (32 / 27) a h).IsSupportedIn h a (4 * a / 3) := fun j μ ne => by
  have lt : j < windowCount (32 / 27) a h μ := by simpa [ofCount_apply] using ne
  obtain ⟨lt, left, right⟩ := (lt_windowCount_iff pos hh.ne' (by norm_num)).1 lt
  have nonneg : 0 ≤ a / 8 * (j / (h - 1 : ℕ)) := by positivity
  exact ⟨lt, by linarith, by linarith⟩

theorem lt_windowCount_iff_below_sides (pos : 0 < a) (hh : 1 < h) {j : ℕ} {μ : ℝ} :
    j < windowCount (32 / 27) a h μ ↔
      j < h ∧ j < (h - 1 : ℕ) * (8 * (μ / a - 1)) ∧ j ≤ (h - 1 : ℕ) * (9 - 27 / 4 * (μ / a)) := by
  let s : ℝ := j / (h - 1 : ℕ)
  have h_pos : (0 : ℝ) < (h - 1 : ℕ) := mod_cast by omega
  calc _ ↔ j < h ∧ 1 + s / 8 < μ / a ∧ μ / a ≤ 32 / 27 * (9 / 8 - s / 8) := by
        rw [lt_windowCount_iff pos hh.ne' (by norm_num), lt_div_iff₀ pos, div_le_iff₀ pos]
        grind
    _ ↔ j < h ∧ s < 8 * (μ / a - 1) ∧ s ≤ 9 - 27 / 4 * (μ / a) := by grind
    _ ↔ _ := by rw [div_lt_iff₀' h_pos, div_le_iff₀' h_pos]

noncomputable def tentFunction₅ (u : ℝ) : ℝ := max 0 (min (3 * u - 2) (2 - u))

local notation "rise" x:max => tentFunction₅ (x / (3 / 2))
local notation "fall" x:max => tentFunction₅ (x / (2 / 3))

variable {L : Type} [Field L] [NumberField L] {S : HeightBoundParameters L}

structure IsLeastLevel {I : Type} [Fintype I] (P : I → ℕ → Probe S) (w : I → ℝ≥0)
    (g : DigitProfile) : Prop where
  sum_eq_one : ∑ i, w i = 1
  le_support : g ≤ (1 : ℝ≥0) • S.supportWindow
  le_halfSumDensity i (j : ℕ) μ : g j μ ≠ 0 → j ≤ halfSumDensity (P i) S.n μ ∧
    ∀ s, 2 * (P i s).r ≤ 5 * μ
  exists_low μ : S.fullWindowLowerEnd < μ → ∃ J : Finset I, ∑ i ∈ J, w i = 51⁻¹ ∧
    ∀ i ∈ J, halfSumDensity (P i) S.n μ ≤ ∑ j ∈ .range S.n, g j μ

namespace HeightBoundParameters

variable (ha : a ∈ Icc (4 * S.leastWeight) S.ϖ)
include ha

theorem pos_of_mem : 0 < a := by
  linarith [ha.1, S.leastWeight_pos]

theorem exists_density_eq_tentFunction {c : ℝ} (hc : c ∈ Icc (1 / 4) (3 / 2)) : ∃ P : Probe S, P.r = c * a ∧
    ∀ μ : ℝ, 3 * a / 5 ≤ μ → 2 * P.r ≤ 5 * μ ∧ P.density μ = tentFunction₅ (μ / a / c) := by
  have pos := pos_of_mem ha
  obtain ⟨lower, upper⟩ : c * a ∈ Icc (1 / 4 * a) (3 / 2 * a) := ⟨by grw [hc.1], by grw [hc.2]⟩
  let P : Probe S :=
    ⟨.mk (c * a) (by linarith), by push_cast; linarith [ha.1], by rify; linarith [ha.2]⟩
  refine ⟨P, rfl, fun μ le => ?_⟩
  have r_le : 2 * P.r ≤ 5 * μ := by push_cast [P]; linarith
  exact ⟨r_le, (P.coe_density_eq r_le).trans (by push_cast [P, tentFunction₅]; ring_nf)⟩

theorem exists_halfSumDensity_eq {p q : ℕ} (le : p + q ≤ S.n) :
    ∃ T : ℕ → Probe S, ∀ μ : ℝ, 3 * a / 5 ≤ μ → (∀ s, 2 * (T s).r ≤ 5 * μ) ∧
      halfSumDensity T S.n μ = (p * rise (μ / a) + q * fall (μ / a)) / 2 := by
  obtain ⟨A, -, tentA⟩ := exists_density_eq_tentFunction ha (c := 3 / 2) (by norm_num)
  obtain ⟨B, -, tentB⟩ := exists_density_eq_tentFunction ha (c := 2 / 3) (by norm_num)
  obtain ⟨O, -, tentO⟩ := exists_density_eq_tentFunction ha (c := 3 / 10) (by norm_num)
  obtain ⟨r, n_eq⟩ := exists_add_of_le le
  let T (s : ℕ) := if s < p then A else if s < p + q then B else O
  refine ⟨T, fun μ large => ⟨by grind, ?_⟩⟩
  have rising (s) (hs : s ∈ Finset.range p) : (T s).density μ = rise (μ / a) := by
    simp [T, Finset.mem_range.1 hs, tentA μ large]
  have falling (s) (hs : s ∈ Finset.range q) : (T (p + s)).density μ = fall (μ / a) := by
    simp [T, Finset.mem_range.1 hs, tentB μ large]
  have idle (s) := calc ((T (p + q + s)).density μ : ℝ)
    _ = tentFunction₅ (μ / a / (3 / 10)) := by simp [T, add_assoc, tentO μ large]
    _ = 0 := by
        have le_div : 3 / 5 ≤ μ / a := (le_div_iff₀ (pos_of_mem ha)).2 (by linarith)
        exact max_eq_left (min_le_of_right_le (by linarith))
  calc (halfSumDensity T S.n μ : ℝ)
    _ = (∑ s ∈ .range p, ((T s).density μ : ℝ) +
          ∑ s ∈ .range q, ((T (p + s)).density μ : ℝ) +
          ∑ s ∈ .range r, ((T (p + q + s)).density μ : ℝ)) / 2 := by
        simp [halfSumDensity_apply, n_eq, Finset.sum_range_add]
    _ = (p * rise (μ / a) + q * fall (μ / a)) / 2 := by
        rw [Finset.sum_congr rfl rising, Finset.sum_congr rfl falling]
        simp [idle]

theorem exists_tent_weights_le_card_density_eq_zero {l : ℝ} (pos : 0 < l) :
    ∃ K ≠ 0, ∃ P : Fin (48 * K) → Probe S,
      (∀ j, ∀ μ ∈ Ioc a (4 * a / 3), 2 * (P j).r ≤ 5 * μ ∧ (8⁻¹ : ℝ) ≤ (P j).density μ) ∧
      ∀ μ ∈ Ioc l (3 * a / 5), K ≤ #{j | (P j).density μ = 0} := by
  have a_pos := pos_of_mem ha
  let K := ⌈a / l⌉₊
  have K_pos : (0 : ℝ) < K := by positivity
  let c (j : ℕ) : ℝ := 5 / 7 + j / (70 * K)
  have c_mem (j : Fin (48 * K)) : c j ∈ Icc (5 / 7) (7 / 5) := by
    have part : j / (70 * K) ≤ (48 / 70 : ℝ) := by
      grw [j.2, Nat.cast_mul, mul_div_mul_right _ _ K_pos.ne', Nat.cast_ofNat]
    exact ⟨le_add_of_nonneg_right (by positivity), by grind⟩
  choose P r_eq tents using fun j : Fin (48 * K) =>
    exists_density_eq_tentFunction ha (Icc_subset_Icc (by norm_num) (by norm_num) (c_mem j))
  refine ⟨K, mod_cast K_pos.ne', P, fun j μ ⟨lt, le⟩ => ?high, fun μ ⟨lt, le⟩ => ?stable⟩
  case high =>
    obtain ⟨r_le, density_eq⟩ := tents j μ (by linarith)
    obtain ⟨lower, upper⟩ := c_mem j
    have ratio : μ / a / c j ∈ Icc (5 / 7) (28 / 15) := by
      rw [div_div, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> nlinarith
    exact ⟨r_le, by grind [tentFunction₅]⟩
  have μ_pos : 0 < μ := pos.trans lt
  let t := a / μ / (70 * K)
  have short : t ≤ 1 / 14 := by
    unfold t
    grw [← lt, Nat.le_ceil (a / l), div_mul_cancel_right₀ K_pos.ne']
    norm_num
  have long : 8 / 7 ≤ (48 * K : ℕ) * t := by
    unfold t
    grw [le]
    exact le_of_eq (by push_cast; field)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  grw [le_card_far_from_odd (5 / 7 * a / μ) short long, mul_comm]
  gcongr with j
  intro far
  have phase : (P j).r / μ = 5 / 7 * a / μ + j * t := by
    rw [r_eq]
    ring
  rw [← phase] at far
  have stable : (P j).r * (P j).density μ / μ = 0 :=
    ((P j).mul_density_div μ_pos).trans (max_eq_right (by linarith [far ((P j).index μ)]))
  simpa [μ_pos.ne', (P j).r_pos.ne'] using stable

variable (hh : 1 < h) (hn : 16 * h ≤ S.n) (k : ℕ)
include hh hn

local notation "g" => DigitProfile.take k (windowStack (32 / 27) a h)

theorem exists_three_levels : ∃ T : Fin 3 → ℕ → Probe S, ∀ μ : ℝ, 3 * a / 5 ≤ μ →
    (∀ i s, 2 * (T i s).r ≤ 5 * μ) ∧
    (∀ j, g j μ ≠ 0 → ∀ i, j ≤ halfSumDensity (T i) S.n μ) ∧
    ∃ i, halfSumDensity (T i) S.n μ ≤ ∑ j ∈ .range S.n, g j μ := by
  let h' := h - 1
  let top := min k h
  have a_pos := pos_of_mem ha
  choose T tents using fun i => exists_halfSumDensity_eq ha (p := ![8 * h', 0, 3 * top] i)
    (q := ![0, 9 * h', 4 * top] i) (by fin_cases i <;> simp <;> omega)
  refine ⟨T, fun μ large => ⟨fun i => (tents i μ large).1, ?_⟩⟩
  set x := μ / a
  let H (i : Fin 3) := halfSumDensity (T i) S.n μ
  have level₀ : H 0 = 8 * h' * rise x / 2 := by simpa using (tents 0 μ large).2
  have level₁ : H 1 = 9 * h' * fall x / 2 := by simpa using (tents 1 μ large).2
  have level₂ : H 2 = (3 * top * rise x + 4 * top * fall x) / 2 := by
    simpa using (tents 2 μ large).2
  change (∀ j, g j μ ≠ 0 → ∀ i, j ≤ H i) ∧ ∃ i, H i ≤ ∑ j ∈ .range S.n, g j μ
  obtain outside | ⟨x_gt, x_le⟩ : (x ≤ 1 ∨ 4 / 3 < x) ∨ 1 < x ∧ x ≤ 4 / 3 := by grind
  ·
    have zero (j) : g j μ = 0 := by
      by_contra ne
      obtain ⟨-, left, right⟩ := (isSupportedIn_windowStack a_pos hh).of_le (take_le _ k) ne
      obtain before | after := outside
      · exact before.not_gt ((one_lt_div a_pos).2 left)
      · exact after.not_ge ((div_le_iff₀ a_pos).2 (by linarith))
    obtain ⟨i, low⟩ : ∃ i, (H i : ℝ) = 0 := by
      obtain before | after := outside
      ·
        have not_begun : rise x = 0 := max_eq_left (min_le_of_left_le (by linarith))
        exact ⟨0, by simp [level₀, not_begun]⟩
      ·
        have ended : fall x = 0 := max_eq_left (min_le_of_right_le (by linarith))
        exact ⟨1, by simp [level₁, ended]⟩
    exact ⟨fun j ne => absurd (zero j) ne, i, by simpa [zero] using low⟩
  have rise_eq : rise x = 2 * x - 2 := by
    rw [tentFunction₅, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have fall_eq : fall x = 2 - 3 / 2 * x := by
    rw [tentFunction₅, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have line₀ : H 0 = h' * (8 * (x - 1)) := by linear_combination level₀ + 4 * h' * rise_eq
  have line₁ : H 1 = h' * (9 - 27 / 4 * x) := by linear_combination level₁ + 9 / 2 * h' * fall_eq
  have line₂ : H 2 = (top : ℝ) := by
    rw [level₂, rise_eq, fall_eq]
    ring
  let f := min k (windowCount (32 / 27) a h μ)
  have count (j) : g j μ = if j < f then 1 else 0 := by simp [f, take_apply, ofCount_apply, ite_and]
  have digit (j : ℕ) : j < f ↔ j < H 0 ∧ j ≤ H 1 ∧ j < H 2 := by
    calc j < f ↔ j < h' * (8 * (x - 1)) ∧ j ≤ h' * (9 - 27 / 4 * x) ∧ j < top := by
          rw [lt_min_iff, lt_min_iff, lt_windowCount_iff_below_sides a_pos hh]
          tauto
      _ ↔ (j : ℝ) < H 0 ∧ (j : ℝ) ≤ H 1 ∧ (j : ℝ) < H 2 := by rw [line₀, line₁, line₂, Nat.cast_lt]
      _ ↔ j < H 0 ∧ j ≤ H 1 ∧ j < H 2 := by norm_cast
  have below_levels (j) (ne : g j μ ≠ 0) : ∀ i, j ≤ H i := by
    have lt : j < f := by simpa [count] using ne
    obtain ⟨left, right, top⟩ := (digit j).1 lt
    simpa [Fin.forall_fin_succ] using ⟨left.le, right, top.le⟩
  have count_le : windowCount (32 / 27) a h μ ≤ h := (isIndicatorSum_windowCount a_pos).apply_le μ
  have total : ∑ j ∈ .range S.n, g j μ = f := by
    simp [count, show f ≤ S.n by omega, Finset.range_eq_Ico, -Nat.Ico_zero_eq_range]
  have low : ∃ i, H i ≤ f := by
    by_contra! below : ∀ i, f < H i
    exact lt_irrefl f ((digit f).2 ⟨below 0, (below 1).le, below 2⟩)
  exact ⟨below_levels, by rwa [total]⟩

theorem exists_isLeastLevel :
    ∃ (I : Type) (_ : Fintype I) (P : I → ℕ → Probe S) (w : I → ℝ≥0), IsLeastLevel P w g := by
  have a_pos := pos_of_mem ha
  obtain ⟨T, three⟩ := exists_three_levels ha hh hn k
  obtain ⟨K, hK, Q, high, stable⟩ :=
    exists_tent_weights_le_card_density_eq_zero ha S.fullWindowLowerEnd_pos
  let P : Fin 3 ⊕ Fin (48 * K) → ℕ → Probe S := Sum.elim T fun b _ => Q b
  let w : Fin 3 ⊕ Fin (48 * K) → ℝ≥0 := Sum.elim 51⁻¹ fun _ => 51⁻¹ / K
  have constant (b μ) : halfSumDensity (P (.inr b)) S.n μ = S.n * (Q b).density μ / 2 := by
    simp [P, halfSumDensity_apply]
  have inside : (g).IsSupportedIn h a (4 * a / 3) :=
    (isSupportedIn_windowStack a_pos hh).of_le (take_le _ k)
  have sum_eq_one : ∑ i, w i = 1 := calc
    _ = 3 * 51⁻¹ + 48 * K * (51⁻¹ / K : ℝ≥0) := by simp [w]
    _ = 1 := by field
  have le_support : g ≤ (1 : ℝ≥0) • S.supportWindow := by
    have wide : (g).IsSupportedIn S.n S.supportLowerEnd S.upperEnd := inside.mono (by omega)
      (by linarith [ha.1, S.supportLowerEnd_le_leastWeight, S.supportLowerEnd_pos])
      (by push_cast; linarith [ha.2])
    refine le_def.2 fun j μ => ?_
    obtain zero | ne := eq_or_ne (g j μ) 0
    · simp [zero]
    calc g j μ ≤ 1 := by
          rw [take_apply, ofCount_apply]
          split_ifs <;> simp
      _ = ((1 : ℝ≥0) • S.supportWindow) j μ := by rw [one_smul, window_apply, if_pos (wide ne)]
  have le_halfSumDensity (i) (j : ℕ) (μ : ℝ) (ne : g j μ ≠ 0) :
      j ≤ halfSumDensity (P i) S.n μ ∧ ∀ s, 2 * (P i s).r ≤ 5 * μ := by
    obtain ⟨lt, mem⟩ : j < h ∧ μ ∈ Ioc a (4 * a / 3) := inside ne
    obtain side | b := i
    ·
      obtain ⟨r_le, below, -⟩ := three μ (by linarith [mem.1])
      exact ⟨below j ne side, r_le side⟩
    ·
      obtain ⟨r_le, large⟩ : 2 * (Q b).r ≤ 5 * μ ∧ (8⁻¹ : ℝ) ≤ (Q b).density μ := high b μ mem
      have digit_le : (16 * j : ℝ) ≤ S.n := mod_cast by omega
      have below : (j : ℝ) ≤ halfSumDensity (P (.inr b)) S.n μ := calc
        _ ≤ (S.n * 8⁻¹ / 2 : ℝ) := by linarith
        _ ≤ S.n * (Q b).density μ / 2 := by gcongr
        _ = halfSumDensity (P (.inr b)) S.n μ := by simp [constant]
      exact ⟨mod_cast below, fun _ => r_le⟩
  have exists_low (μ : ℝ) (lt : S.fullWindowLowerEnd < μ) : ∃ J : Finset _, ∑ i ∈ J, w i = 51⁻¹ ∧
      ∀ i ∈ J, halfSumDensity (P i) S.n μ ≤ ∑ j ∈ .range S.n, g j μ := by
    obtain large | small := le_total (3 * a / 5) μ
    ·
      obtain ⟨-, -, side, low⟩ := three μ large
      exact ⟨{.inl side}, by simp [w], by simpa [P] using low⟩
    ·
      obtain ⟨J, subset, card_eq : #J = K⟩ := Finset.exists_subset_card_eq (stable μ ⟨lt, small⟩)
      have share := calc ∑ i ∈ J.map .inr, w i
        _ = K * (51⁻¹ / K : ℝ≥0) := by simp [w, card_eq]
        _ = 51⁻¹ := by field
      have level_zero (b) (mem : b ∈ J) : halfSumDensity (P (.inr b)) S.n μ = 0 := by
        simp [constant, (Finset.mem_filter.1 (subset mem)).2]
      exact ⟨J.map .inr, share,
        Finset.forall_mem_map.2 fun b mem => (level_zero b mem).trans_le zero_le⟩
  exact ⟨_, inferInstance, P, w, { sum_eq_one, le_support, le_halfSumDensity, exists_low }⟩

end HeightBoundParameters

end HeightUpperBound
