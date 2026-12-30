import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MassAndRank
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SourceFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Base}

def dg (μ : B.P →₀ ℕ) : ℕ := μ.sum fun _ k => k
abbrev e1 (p : B.P) : B.P →₀ ℕ := Finsupp.single p 1

lemma len_e1 (p : B.P) : len (e1 p) = nm p := by simp [len, e1]
lemma mono_e1 (l : B.P → ℂ) (p : B.P) : mono l (e1 p) = l p := by simp [mono, e1]
lemma len_add (μ ν : B.P →₀ ℕ) : len (μ + ν) = len μ * len ν := by
  unfold len
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p k k' => pow_add _ _ _)
lemma mono_add (l : B.P → ℂ) (μ ν : B.P →₀ ℕ) : mono l (μ + ν) = mono l μ * mono l ν := by
  unfold mono
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p k k' => pow_add _ _ _)
lemma dg_add_e1_eq_add_one (μ : B.P →₀ ℕ) (p : B.P) : dg (μ + e1 p) = dg μ + 1 := by
  unfold dg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [e1]
lemma fact_add_e1 (μ : B.P →₀ ℕ) (p : B.P) : fact (μ + e1 p) = (μ p + 1) * fact μ := by
  unfold fact
  rw [← Finsupp.mul_prod_erase' (μ + e1 p) p (fun _ k => k.factorial) (fun _ => rfl),
    ← Finsupp.mul_prod_erase' μ p (fun _ k => k.factorial) (fun _ => rfl)]
  simp [e1, Finsupp.erase_add, Nat.factorial_succ, mul_assoc]
lemma fact_pos (μ : B.P →₀ ℕ) : 0 < fact μ := Finset.prod_pos fun _ _ => Nat.factorial_pos _
lemma mono_smul (t : ℂ) (l : B.P → ℂ) (μ : B.P →₀ ℕ) : mono (t • l) μ = t ^ dg μ * mono l μ := by
  simp [mono, dg, Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
lemma split_e1 (μ : B.P →₀ ℕ) (p : B.P) (hp : p ∈ μ.support) : μ - e1 p + e1 p = μ := by
  apply tsub_add_cancel_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)

structure Env (B : Base) where
  hM : MeanValueSeriesProperties.Mono
  hB : B.toPlaces.HasBoundedNormMultiplicity
  Y : ℝ
  hY : 1 ≤ Y

variable (E : Env B)
namespace Env
def P : Finset B.P := ((E.hM B.toPlaces E.hB).2.1 E.Y).1.toFinset
def S : Finset (B.P →₀ ℕ) := ((E.hM B.toPlaces E.hB).2.1 E.Y).2.toFinset
lemma mem_iff_norm_le_cutoff {p : B.P} : p ∈ E.P ↔ (nm p : ℝ) ≤ E.Y := Set.Finite.mem_toFinset _
lemma mem_iff_len_le_cutoff {μ : B.P →₀ ℕ} : μ ∈ E.S ↔ (len μ : ℝ) ≤ E.Y := Set.Finite.mem_toFinset _
include E in
lemma len_pos (μ : B.P →₀ ℕ) : 1 ≤ len μ := ((E.hM B.toPlaces E.hB).2.2.2.1 μ μ).2.1
def G : Finset (B.P × (B.P →₀ ℕ)) :=
  (E.P ×ˢ E.S).filter fun x => E.Y < (len (x.2 + e1 x.1) : ℝ)
lemma mem_iff_le_cutoff_and_cutoff_lt_len_add {x : B.P × (B.P →₀ ℕ)} : x ∈ E.G ↔
    ((nm x.1 : ℝ) ≤ E.Y ∧ (len x.2 : ℝ) ≤ E.Y) ∧ E.Y < (len (x.2 + e1 x.1) : ℝ) := by
  simp [G, mem_iff_norm_le_cutoff, mem_iff_len_le_cutoff, Finset.mem_product]
lemma mem_P_of_S {μ : B.P →₀ ℕ} {p : B.P} (hμ : μ ∈ E.S) (hp : p ∈ μ.support) :
    p ∈ E.P ∧ μ - e1 p ∈ E.S := by
  have h := E.mem_iff_len_le_cutoff.1 hμ
  rw [← split_e1 μ p hp, len_add, len_e1, Nat.cast_mul] at h
  have h1 : (1 : ℝ) ≤ len (μ - e1 p) := by exact_mod_cast E.len_pos _
  have h2 : (1 : ℝ) ≤ nm p := by
    have := ((E.hM B.toPlaces E.hB).1 p).2.2.2
    exact_mod_cast (le_trans (by norm_num) this : 1 ≤ nm p)
  rw [mem_iff_norm_le_cutoff, mem_iff_len_le_cutoff]
  constructor <;> nlinarith

def Supp (l : B.P → ℂ) : Prop := ∀ p, p ∉ E.P → l p = 0
def L1 (l : B.P → ℂ) : ℝ := ∑ p ∈ E.P, ‖l p‖
lemma L1_nonneg (l : B.P → ℂ) : 0 ≤ E.L1 l := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma eT_eq (l : B.P → ℂ) (t : ℂ) :
    A6.eT l E.Y t = ∑ μ ∈ E.S, t ^ dg μ * (mono l μ / (fact μ : ℂ)) := by
  have := finsum_mem_eq_finite_toFinset_sum (fun μ : B.P →₀ ℕ => mono (t • l) μ / (fact μ : ℂ))
    ((E.hM B.toPlaces E.hB).2.1 E.Y).2
  refine Eq.trans this ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mono_smul, mul_div_assoc]

lemma hasDeriv (l : B.P → ℂ) (t : ℂ) : HasDerivAt (A6.eT l E.Y)
    (∑ μ ∈ E.S, (dg μ : ℂ) * t ^ (dg μ - 1) * (mono l μ / (fact μ : ℂ))) t := by
  rw [show A6.eT l E.Y = fun t => ∑ μ ∈ E.S, t ^ dg μ * (mono l μ / (fact μ : ℂ)) from funext (E.eT_eq l)]
  exact HasDerivAt.fun_sum fun μ _ => (hasDerivAt_pow (dg μ) t).mul_const _

def term (l : B.P → ℂ) (t : ℂ) (x : B.P × (B.P →₀ ℕ)) : ℂ :=
  t ^ dg x.2 * (l x.1 * mono l x.2 / (fact x.2 : ℂ))

lemma deriv_eq (l : B.P → ℂ) (t : ℂ) :
    (∑ μ ∈ E.S, (dg μ : ℂ) * t ^ (dg μ - 1) * (mono l μ / (fact μ : ℂ))) =
      ∑ x ∈ (E.P ×ˢ E.S).filter (fun x => (len (x.2 + e1 x.1) : ℝ) ≤ E.Y), term l t x := by
  have h1 : ∀ μ : B.P →₀ ℕ, (dg μ : ℂ) * t ^ (dg μ - 1) * (mono l μ / (fact μ : ℂ)) =
      ∑ p ∈ μ.support, (μ p : ℂ) * (t ^ (dg μ - 1) * (mono l μ / (fact μ : ℂ))) := by
    intro μ
    rw [← Finset.sum_mul, mul_assoc]
    simp [dg, Finsupp.sum]
  rw [Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => (x.2, x.1 - e1 x.2)) (fun y _ => ⟨y.2 + e1 y.1, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨μ, p⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp only [Finset.mem_filter, Finset.mem_product, split_e1 μ p hx.2]
    exact ⟨E.mem_P_of_S hx.1 hx.2, E.mem_iff_len_le_cutoff.1 hx.1⟩
  · rintro ⟨p, μ⟩ hy
    simp only [Finset.mem_filter] at hy
    simp [Finset.mem_sigma, E.mem_iff_len_le_cutoff, hy.2, e1]
  · rintro ⟨μ, p⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp [split_e1 μ p hx.2]
  · rintro ⟨p, μ⟩ _
    simp
  · rintro ⟨μ, p⟩ hx
    simp only [Finset.mem_sigma] at hx
    obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + e1 p := ⟨_, (split_e1 μ p hx.2).symm⟩
    simp only [add_tsub_cancel_right, term, dg_add_e1_eq_add_one, mono_add, mono_e1, fact_add_e1]
    have : (fact ν : ℂ) ≠ 0 := by exact_mod_cast (fact_pos ν).ne'
    have : ((ν p : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (ν p)
    simp [e1]
    field_simp

lemma tsum_l {l : B.P → ℂ} (hl : E.Supp l) : ∑' p, l p = ∑ p ∈ E.P, l p := tsum_eq_sum hl

lemma gT_eq_sum_term {l : B.P → ℂ} (hl : E.Supp l) (t : ℂ) :
    A6.gT l E.Y t = ∑ x ∈ E.G, term l t x := by
  unfold A6.gT
  rw [(E.hasDeriv l t).deriv, E.deriv_eq l t, E.tsum_l hl, E.eT_eq, Finset.sum_mul_sum, ← Finset.sum_product',
    sub_eq_iff_eq_add]
  have : ∀ x : B.P × (B.P →₀ ℕ), l x.1 * (t ^ dg x.2 * (mono l x.2 / (fact x.2 : ℂ))) = term l t x := by
    intro x; unfold term; ring
  simp only [this]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => E.Y < (len (x.2 + e1 x.1) : ℝ))]
  simp only [G, not_lt]

lemma exp_sum_le {l : B.P → ℂ} (hl : E.Supp l) :
    ∑ μ ∈ E.S, ‖mono l μ‖ / (fact μ : ℝ) ≤ Real.exp (E.L1 l) := by
  have h0 : ∀ p ∉ E.P, ‖l p‖ = 0 := fun p hp => by simp [hl p hp]
  have h := ((E.hM B.toPlaces E.hB).2.2.2.2.2.2.2 l (summable_of_ne_finset_zero h0)).2
  rw [tsum_eq_sum h0] at h
  exact sum_le_hasSum E.S (fun μ _ => by positivity) h

lemma eT_le {l : B.P → ℂ} (hl : E.Supp l) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖A6.eT l E.Y t‖ ≤ Real.exp (E.L1 l) := by
  rw [E.eT_eq]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun μ _ => ?_) (E.exp_sum_le hl))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ht)

lemma norm_gT_le_mul_exp {l : B.P → ℂ} (hl : E.Supp l) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖A6.gT l E.Y t‖ ≤ E.L1 l * Real.exp (E.L1 l) := by
  rw [E.gT_eq_sum_term hl]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun x => ‖l x.1‖ * (‖mono l x.2‖ / (fact x.2 : ℝ))) fun x _ => ?_) ?_
  · rw [term, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ht)
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) ?_
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (E.exp_sum_le hl) (E.L1_nonneg l)

lemma eT_zero (l : B.P → ℂ) : A6.eT l E.Y 0 = 1 := by
  rw [E.eT_eq, Finset.sum_eq_single 0]
  · simp [dg, mono, fact]
  · intro μ _ hμ
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hμ
    have : dg μ ≠ 0 := by
      rw [← split_e1 μ p hp, dg_add_e1_eq_add_one]; exact Nat.succ_ne_zero _
    simp [this]
  · intro h
    exact absurd (E.mem_iff_len_le_cutoff.2 (by simp [len, E.hY])) h

lemma cont_eT (l : B.P → ℂ) : Continuous (A6.eT l E.Y) := by
  rw [show A6.eT l E.Y = fun t => ∑ μ ∈ E.S, t ^ dg μ * (mono l μ / (fact μ : ℂ)) from funext (E.eT_eq l)]
  fun_prop
lemma continuous_gT {l : B.P → ℂ} (hl : E.Supp l) : Continuous (A6.gT l E.Y) := by
  rw [show A6.gT l E.Y = fun t => ∑ x ∈ E.G, term l t x from funext (E.gT_eq_sum_term hl)]
  unfold term
  fun_prop

lemma duhamel_truncated_exp {l : B.P → ℂ} (hl : E.Supp l) (u : ℝ) :
    ∫ v in (0 : ℝ)..u, exp (((u : ℂ) - v) * ∑' p, l p) * A6.gT l E.Y v =
      exp ((u : ℂ) * ∑' p, l p) - A6.eT l E.Y u := by
  set Λ := ∑' p, l p with hΛ
  have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => -(exp (((u : ℂ) - v) * Λ) * A6.eT l E.Y v))
      (exp (((u : ℂ) - v) * Λ) * A6.gT l E.Y v) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℂ => exp (((u : ℂ) - v) * Λ)) (exp (((u : ℂ) - v) * Λ) * (-1 * Λ)) (v : ℂ) :=
      (((hasDerivAt_id (v : ℂ)).const_sub (u : ℂ)).mul_const Λ).cexp
    have h2 := ((h1.mul (E.hasDeriv l v)).neg).comp_ofReal
    convert h2 using 1
    · unfold A6.gT
      rw [(E.hasDeriv l v).deriv, ← hΛ]
      ring
  have hc : Continuous fun v : ℝ => exp (((u : ℂ) - v) * Λ) * A6.gT l E.Y v := by
    have := (E.continuous_gT hl).comp continuous_ofReal
    exact Continuous.mul (by fun_prop) this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable _ _)]
  simp [E.eT_zero]
  ring

lemma norm_tsum_le {l : B.P → ℂ} (hl : E.Supp l) : ‖∑' p, l p‖ ≤ E.L1 l := by
  rw [E.tsum_l hl]; exact norm_sum_le _ _

lemma exp_le {l : B.P → ℂ} (hl : E.Supp l) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖exp (w * ∑' p, l p)‖ ≤ Real.exp (E.L1 l) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans (Complex.re_le_norm _) ?_)
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hw) (E.norm_tsum_le hl)

lemma norm_unit {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖(t : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg h0, h1]

lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ v in (0 : ℝ)..1, f v) ^ 2 ≤ ∫ v in (0 : ℝ)..1, f v ^ 2 := by
  set m := ∫ v in (0 : ℝ)..1, f v with hm
  have h : 0 ≤ ∫ v in (0 : ℝ)..1, (f v - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun v _ => sq_nonneg _
  have e : (fun v => (f v - m) ^ 2) = fun v => f v ^ 2 + (-(2 * m) * f v + m ^ 2) := by funext v; ring
  rw [e, intervalIntegral.integral_add ((by fun_prop : Continuous fun v => f v ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun v => -(2 * m) * f v + m ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun v => -(2 * m) * f v).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hm] at h
  simp at h
  nlinarith

lemma sReg_le {l : B.P → ℂ} (hl : E.Supp l) : ‖A6.sReg l E.Y‖ ≤ 2 * Real.exp (3 * E.L1 l) := by
  have hL := E.L1_nonneg l
  have h1 := E.eT_le hl (t := 1) (by simp)
  have h2 : ‖∫ t in (0 : ℝ)..1, A6.eT l E.Y (1 - t) * A6.gT l E.Y t‖ ≤
      Real.exp (3 * E.L1 l) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    have ha := E.eT_le hl (norm_unit (t := 1 - t) (by linarith [ht.2]) (by linarith [ht.1]))
    rw [Complex.ofReal_sub, Complex.ofReal_one] at ha
    refine le_trans (mul_le_mul ha (E.norm_gT_le_mul_exp hl (norm_unit ht.1.le ht.2)) (norm_nonneg _) (Real.exp_nonneg _)) ?_
    rw [show 3 * E.L1 l = E.L1 l + (E.L1 l + E.L1 l) by ring, Real.exp_add, Real.exp_add (E.L1 l)]
    gcongr
    linarith [Real.add_one_le_exp (E.L1 l)]
  have h3 : Real.exp (E.L1 l) ≤ Real.exp (3 * E.L1 l) := Real.exp_le_exp.2 (by linarith)
  unfold A6.sReg
  refine le_trans (norm_add_le _ _) ?_
  simp at h2
  linarith

lemma diff_le {l : B.P → ℂ} (hl : E.Supp l) :
    ‖exp (∑' p, l p) - A6.sReg l E.Y‖ ≤
      Real.exp (E.L1 l) * ∫ t in (0 : ℝ)..1, ‖A6.gT l E.Y t‖ ^ 2 := by
  have hg : Continuous fun t : ℝ => A6.gT l E.Y t := (E.continuous_gT hl).comp continuous_ofReal
  have he : Continuous fun t : ℝ => A6.eT l E.Y (1 - t) := (E.cont_eT l).comp (by fun_prop)
  set Λ := ∑' p, l p with hΛ
  set m := ∫ t in (0 : ℝ)..1, ‖A6.gT l E.Y t‖ with hm
  have hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖exp ((1 - (t : ℂ)) * Λ) - A6.eT l E.Y (1 - t)‖ ≤ Real.exp (E.L1 l) * m := by
    intro t ht
    have h := E.duhamel_truncated_exp hl (1 - t)
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hΛ] at h
    rw [← h]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := fun v => Real.exp (E.L1 l) * ‖A6.gT l E.Y v‖)
      (by linarith [ht.2]) (ae_of_all _ fun v hv => ?_) ((continuous_const.mul hg.norm).intervalIntegrable _ _)) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right (E.exp_le hl ?_) (norm_nonneg _)
      have := norm_unit (t := 1 - t - v) (by linarith [hv.2]) (by linarith [hv.1, ht.1])
      simpa using this
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith [ht.2]) (by linarith [ht.1])
        (ae_of_all _ fun _ => norm_nonneg _) (hg.norm.intervalIntegrable _ _)
  have key : exp Λ - A6.sReg l E.Y =
      ∫ t in (0 : ℝ)..1, (exp ((1 - (t : ℂ)) * Λ) - A6.eT l E.Y (1 - t)) * A6.gT l E.Y t := by
    have h := E.duhamel_truncated_exp hl 1
    simp only [Complex.ofReal_one, one_mul, ← hΛ] at h
    simp only [sub_mul (exp _)]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => exp ((1 - (t : ℂ)) * Λ) * A6.gT l E.Y t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => A6.eT l E.Y (1 - t) * A6.gT l E.Y t).intervalIntegrable _ _), h]
    unfold A6.sReg
    ring
  rw [key]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun t => Real.exp (E.L1 l) * m * ‖A6.gT l E.Y t‖)
    zero_le_one (ae_of_all _ fun t ht => ?_) ((continuous_const.mul hg.norm).intervalIntegrable _ _)) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hR t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  · rw [intervalIntegral.integral_const_mul, ← hm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [← sq]
    exact sq_integral_le hg.norm

end Env
end ArtinGaloisProofs.SourceFactorBound
