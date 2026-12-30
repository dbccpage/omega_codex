import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
section
variable {K L : Type} [Field K] [Field L]
def ps (B : Multiset K) (n : ℕ) : K := (B.map (· ^ n)).sum
def mm (B C : Multiset K) : Multiset K := B.bind fun x => C.map (x * ·)
@[simp] theorem ps_zero (n : ℕ) : ps (0 : Multiset K) n = 0 := rfl
@[simp] theorem ps_add (B C : Multiset K) (n : ℕ) : ps (B + C) n = ps B n + ps C n := by simp [ps]
@[simp] theorem ps_single (x : K) (n : ℕ) : ps {x} n = x ^ n := by simp [ps]
@[simp] theorem ps_cons (x : K) (B : Multiset K) (n : ℕ) : ps (x ::ₘ B) n = x ^ n + ps B n := by simp [ps]
@[simp] theorem ps_one (B : Multiset K) : ps B 1 = B.sum := by simp [ps]
theorem ps_smul (B : Multiset K) (x : K) (n : ℕ) : ps (B.map (x * ·)) n = x ^ n * ps B n := by
  simp [ps, mul_pow, Multiset.sum_map_mul_left]
theorem ps_nsmul (B : Multiset K) (c n : ℕ) : ps (c • B) n = c * ps B n := by simp [ps, Multiset.map_nsmul, Multiset.sum_nsmul]
theorem powerSum_pairwiseMul (B C : Multiset K) (n : ℕ) : ps (mm B C) n = ps B n * ps C n := by
  induction B using Multiset.induction_on with
  | empty => simp [mm]
  | cons x B ih => rw [mm, Multiset.cons_bind, ps_add, ps_smul, ← mm, ih, ps_cons, add_mul]
theorem mem_pairwiseMul {B C : Multiset K} {z : K} : z ∈ mm B C ↔ ∃ x ∈ B, ∃ y ∈ C, x * y = z := by simp [mm]
theorem ps_map (f : K →+* L) (B : Multiset K) (n : ℕ) : ps (B.map f) n = f (ps B n) := by simp [ps, map_multiset_sum]
theorem ps_pow (B : Multiset K) (k n : ℕ) : ps (B.map (· ^ k)) n = ps B (k * n) := by simp [ps, pow_mul]
theorem ps_sum {ι : Type} (s : Finset ι) (B : ι → Multiset K) (n : ℕ) : ps (∑ i ∈ s, B i) n = ∑ i ∈ s, ps (B i) n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [Finset.sum_insert h, ih]
theorem ps_filter (B : Multiset K) {n : ℕ} (hn : 1 ≤ n) : ps (B.filter (· ≠ 0)) n = ps B n := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    by_cases h : x = 0
    · rw [Multiset.filter_cons_of_neg _ (by simpa using h), ih, h]; simp [show n ≠ 0 by omega]
    · rw [Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ h, ps_cons, ps_cons, ih]
theorem ps_inj [CharZero K] {B C : Multiset K} (hB : 0 ∉ B) (hC : 0 ∉ C) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ps B n = ps C n) : B = C :=
  (localSystem_roots_holds K B C hB hC).2 n₀ h
theorem ps_cnt [CharZero K] {B C : Multiset K} (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ps B n = ps C n) {x : K} (hx : x ≠ 0) : B.count x = C.count x := by
  have := ps_inj (B := B.filter (· ≠ 0)) (C := C.filter (· ≠ 0)) (by simp) (by simp) (n₀ + 1) fun n hn => by
    rw [ps_filter _ (by omega), ps_filter _ (by omega), h n (by omega)]
  simpa [Multiset.count_filter, hx] using congrArg (Multiset.count x) this
theorem ps_of_cnt {B C : Multiset K} (h : ∀ x ≠ 0, B.count x = C.count x) {n : ℕ} (hn : 1 ≤ n) : ps B n = ps C n := by
  rw [← ps_filter B hn, ← ps_filter C hn]
  congr 1; ext x
  by_cases hx : x = 0 <;> simp [Multiset.count_filter, hx, h]
theorem ps_sub (B C : Multiset K) (n : ℕ) : ps (B - C) n - ps (C - B) n = ps B n - ps C n := by
  have : B - C + C = C - B + B := by ext x; simp; omega
  have := congrArg (ps · n) this
  simp only [ps_add] at this
  linear_combination this
end
theorem ps_le {B : Multiset ℂ} {ρ : ℝ} (h : ∀ x ∈ B, ‖x‖ ≤ ρ) (n : ℕ) : ‖ps B n‖ ≤ B.card * ρ ^ n := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    have := ih fun y hy => h y (by simp [hy])
    have h2 : ‖x ^ n‖ ≤ ρ ^ n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h x (by simp)) n
    rw [ps_cons]; refine (norm_add_le _ _).trans ?_
    simp; rw [norm_pow] at h2; linarith
def av (y : ℂ) (s : ℕ → ℂ) (N : ℕ) : ℂ := (N⁻¹ : ℝ) • ∑ n ∈ Finset.range N, s (n + 1) / y ^ (n + 1)
theorem av1 {x y : ℂ} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖) : Tendsto (av y (x ^ ·)) atTop (𝓝 (if y = x then 1 else 0)) := by
  split_ifs with e
  · subst e
    have := (tendsto_const_nhds (x := (1 : ℂ)) (f := (atTop : Filter ℕ))).cesaro_smul
    convert this using 2 with N; simp [av, hy]
  · have h1 : x / y ≠ 1 := fun h => e ((div_eq_one_iff_eq hy).1 h).symm
    have h2 : ‖x / y‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    refine squeeze_zero_norm (a := fun N : ℕ => (2 / ‖x / y - 1‖) / N) (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat _)
    have : ∑ n ∈ Finset.range N, x ^ (n + 1) / y ^ (n + 1) = ((x / y) ^ (N + 1) - x / y) / (x / y - 1) := by
      simp only [← div_pow]
      simp only [pow_succ, ← Finset.sum_mul, geom_sum_eq h1]; ring
    rw [av, this, norm_smul, norm_div, div_eq_inv_mul _ (N : ℝ), Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    have : ‖(x / y) ^ (N + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h2
    linarith
theorem av2 {B : Multiset ℂ} {y : ℂ} (hy : y ≠ 0) (h : ∀ x ∈ B, ‖x‖ ≤ ‖y‖) : Tendsto (av y (ps B)) atTop (𝓝 (B.count y)) := by
  induction B using Multiset.induction_on with
  | empty => simpa [show av y (ps 0) = fun _ => 0 by ext; simp [av]] using tendsto_const_nhds
  | cons x B ih =>
    have := (ih fun y hy => h y (by simp [hy])).add (av1 hy (h x (by simp)))
    convert this using 2 with N
    · simp [av, add_div, Finset.sum_add_distrib]; ring
    · rw [Multiset.count_cons]; push_cast; rfl
theorem av3 (B C : Multiset ℂ) {β : ℂ} (h0 : β ≠ 0) (h : B.count β ≠ C.count β) : ∃ b : ℂ, ‖β‖ ≤ ‖b‖ ∧ B.count b ≠ C.count b ∧
    ∀ y : ℂ, ‖y‖ = ‖b‖ → Tendsto (av y fun n => ps B n - ps C n) atTop (𝓝 (B.count y - C.count y)) := by
  have hm : ∀ x, x ∈ (B - C + (C - B)).toFinset ↔ B.count x ≠ C.count x := fun x => by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]; simp; omega
  obtain ⟨b, hb, H⟩ := Finset.exists_max_image _ (fun x : ℂ => ‖x‖) ⟨β, (hm β).2 h⟩
  have h1 := H β ((hm β).2 h)
  refine ⟨b, h1, (hm b).1 hb, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ (norm_pos_iff.2 h0).trans_le h1)
  have := (av2 (B := B - C) hy0 fun x hx => hy ▸ H x (by simp [hx])).sub (av2 (B := C - B) hy0 fun x hx => hy ▸ H x (by simp [hx]))
  convert this using 2 with N
  · simp only [av, ← ps_sub B C, sub_div, Finset.sum_sub_distrib, smul_sub]
  · have : (B - C).count y + C.count y = (C - B).count y + B.count y := by simp; omega
    have := congrArg (Nat.cast : ℕ → ℂ) this
    push_cast at this
    linear_combination -this
theorem bdd {B C : Multiset ℂ} {c ρ : ℝ} (h0 : 0 ≤ ρ) (h : ∀ n, 1 ≤ n → ‖ps B n - ps C n‖ ≤ c * ρ ^ n) {β : ℂ} (hβ : ρ < ‖β‖) : B.count β = C.count β := by
  by_contra hne
  obtain ⟨b, h1, h2, h3⟩ := av3 B C (norm_pos_iff.1 (h0.trans_lt hβ)) hne
  have hb := hβ.trans_le h1
  have : Tendsto (fun n => (ps B (n + 1) - ps C (n + 1)) / b ^ (n + 1)) atTop (𝓝 0) := by
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ / ‖b‖) (by positivity) ((div_lt_one (h0.trans_lt hb)).2 hb)).comp (tendsto_add_atTop_nat 1)).const_mul c
    rw [mul_zero] at t
    refine squeeze_zero_norm (fun n => ?_) t
    simp only [Function.comp, norm_div, norm_pow, div_pow, ← mul_div_assoc]
    gcongr; exact h _ (by omega)
  have := tendsto_nhds_unique (h3 b rfl) this.cesaro_smul
  exact h2 (by exact_mod_cast sub_eq_zero.1 this)
theorem eq_zero_of_nonneg_powerSum_pringsheim {B C : Multiset ℂ} {ρ : ℝ} {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (h : ∀ n, 1 ≤ n → (s n : ℂ) = ps B n - ps C n) (hB : ∀ x ∈ B, ‖x‖ = ρ)
    (hc : B.count (ρ : ℂ) ≤ C.count (ρ : ℂ)) {n : ℕ} (hn : 1 ≤ n) : s n = 0 := by
  suffices ∀ x ≠ 0, B.count x = C.count x by have := h n hn; rw [ps_of_cnt ‹_› hn, sub_self] at this; exact_mod_cast this
  intro β h0
  by_contra hne
  obtain ⟨b, h1, h2, h3⟩ := av3 B C h0 hne
  have := le_of_tendsto_of_tendsto' (h3 b rfl).norm ((Complex.continuous_re.tendsto _).comp (h3 (‖b‖ : ℝ) (by simp))) fun N => by
    simp only [Function.comp, av, norm_smul, Complex.smul_re, Complex.re_sum, smul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
    rw [← h _ (by omega), norm_div, norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (hs _)]
  have h4 : (B.count b : ℂ) - C.count b ≠ 0 := fun e => h2 (by exact_mod_cast sub_eq_zero.1 e)
  have h5 := (norm_pos_iff.2 h4).trans_le this
  simp only [Complex.sub_re, Complex.natCast_re, sub_pos, Nat.cast_lt] at h5
  have := hB _ (Multiset.count_pos.1 (Nat.zero_lt_of_lt h5))
  rw [Complex.norm_real, norm_norm] at this
  rw [this] at h5; omega
theorem cntTop {B C T L : Multiset ℂ} {ρ : ℝ} (h0 : 0 < ρ) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ps B n - ps C n = ps T n - ps L n) (hB : ∀ x ∈ B, ‖x‖ = ρ) (hT : ∀ x ∈ T, ‖x‖ = ρ)
    (hL : ∀ x ∈ L, ‖x‖ < ρ) (hc : B.card ≤ T.card) : B = T ∧ ∀ x ∈ C, ‖x‖ < ρ := by
  have h1 : ∀ x : ℂ, ρ ≤ ‖x‖ → B.count x = T.count x + C.count x := fun x hx => by
    have := ps_cnt (B := B + L) (C := T + C) n₀ (fun n hn => by simp only [ps_add]; linear_combination h n hn) (norm_pos_iff.1 (h0.trans_le hx))
    simpa [Multiset.count_eq_zero_of_notMem fun h => (hL x h).not_ge hx] using this
  have h2 : T = B := Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun x => by
    by_cases hx : x ∈ T
    · rw [h1 x (hT x hx).ge]; omega
    · simp [Multiset.count_eq_zero_of_notMem hx]) hc
  refine ⟨h2.symm, fun x hx => not_le.1 fun hle => ?_⟩
  have := h1 x hle
  have := Multiset.count_pos.2 hx
  rw [h2] at *; omega
end PadicSections.G.FunctionFieldLanglands.GenericPurity
