import Gln.ForMathlib.ClassField.RayClassGroup
import Gln.ForMathlib.LFunction.Dedekind.VonMangoldtFunction
later_mathlib

open Complex Filter IsDedekindDomain Module
open scoped Classical

theorem Finsupp.hasProd_one_sub_of_hasSum {ι : Type*} {c : (ι →₀ ℤ) → ℂ} {L : ℂ}
    (hL : HasSum (fun a => if 0 ≤ a then c a else 0) L) (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) :
    HasProd (fun w => 1 - c (single w 1)) L⁻¹ := by
  let t (w : ι) := c (single w 1)
  let g (T : Finset ι) (a : ι →₀ ℤ) := if 0 ≤ a ∧ ∀ v ∈ T, a v = 0 then c a else 0
  have remove {w T} (hw : w ∉ T) (a) : g (T.cons w hw) a = g T a - t w * g T (a - single w 1) := by
    have multiple_iff : 0 ≤ a - single w 1 ↔ 0 ≤ a ∧ a w ≠ 0 := by
      simp only [sub_nonneg, le_def]
      grind
    by_cases multiple : 0 ≤ a - single w 1
    · have split : c a = t w * c (a - single w 1) := by simp [t, ← map_add _ multiple]
      simp +contextual [g, multiple, multiple_iff.1 multiple, split,
        single_eq_of_ne (ne_of_mem_of_not_mem _ hw)]
    ·
      grind
  have sieve (T) : HasSum (g T) ((∏ v ∈ T, (1 - t v)) * L) := by
    induction T using Finset.cons_induction with
    | empty => simpa [g] using hL
    | cons w T hw ih =>
      rw [Finset.prod_cons, mul_assoc, one_sub_mul, funext (remove hw)]
      exact ih.sub (((Equiv.subRight (single w 1)).hasSum_iff.2 ih).mul_left (t w))
  have limit (a) : ∀ᶠ T in atTop, g T a = if a = 0 then 1 else 0 := by
    filter_upwards [eventually_ge_atTop a.support] with T subset
    have iff : (∀ v ∈ T, a v = 0) ↔ a = 0 := by
      rw [Finsupp.ext_iff]
      grind
    by_cases zero : a = 0 <;> simp [g, iff, zero, map_zero]
  have dominated (T a) : ‖g T a‖ ≤ ‖if 0 ≤ a then c a else 0‖ := by grind [norm_nonneg, norm_zero]
  have sums : Tendsto (fun T => (∏ v ∈ T, (1 - t v)) * L) atTop (nhds 1) := by
    simpa only [(sieve _).tsum_eq, tsum_ite_eq] using tendsto_tsum_of_dominated_convergence
      hL.summable.norm (fun a => tendsto_nhds_of_eventually_eq (limit a)) (.of_forall dominated)
  have ne : L ≠ 0 := fun zero => by simp [zero] at sums
  simpa [HasProd, ne] using sums.mul_const L⁻¹

theorem hasSum_LSeries_sum {α : Type*} {N : α → ℕ} {F : ℕ → Finset α}
    (mem_iff : ∀ {n x}, x ∈ F n ↔ N x = n) (w : α → ℂ) {s : ℂ} (hs : s ≠ 0)
    (summable : LSeriesSummable (fun n => ∑ x ∈ F n, ‖w x‖) s) :
    HasSum (fun x => w x / (N x : ℂ) ^ s) (LSeries (fun n => ∑ x ∈ F n, w x) s) := by
  set u := fun x => w x / (N x : ℂ) ^ s
  have term_eq (n) : LSeries.term (fun n => ∑ x ∈ F n, w x) s n = ∑ x ∈ F n, u x := by
    rw [LSeries.term_of_ne_zero' hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [← mem_iff.1 mem]
  have norm_eq (n) : ‖LSeries.term (fun n => ∑ x ∈ F n, ‖w x‖) s n‖ = ∑ x ∈ F n, ‖u x‖ := by
    rw [LSeries.term_of_ne_zero' hs, norm_div, ← ofReal_sum, Complex.norm_of_nonneg (by positivity),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [norm_div, mem_iff.1 mem]
  have converges : Summable u := .of_norm <|
    (summable_partition (s := (F ·)) (fun _ => norm_nonneg _) (by simp [mem_iff])).2
      ⟨fun n => (F n).summable (‖u ·‖),
        by simpa [norm_eq, Finset.sum_attach _ (‖u ·‖)] using summable.norm⟩
  have fibre (n) : N ⁻¹' {n} = F n := by ext; simp [mem_iff]
  rw [converges.hasSum_iff, ← (converges.hasSum.tsum_fiberwise N).tsum_eq]
  exact tsum_congr fun n => by rw [term_eq, fibre, Finset.tsum_subtype']

namespace NumberField

open Divisor

variable {K : Type*} [Field K] [NumberField K]

theorem norm_absNorm_cpow_neg_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos (HeightOneSpectrum.one_lt_absNorm v).pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast HeightOneSpectrum.one_lt_absNorm v)
    (by linarith)

variable (K) in
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  obtain ⟨σ, ne_zero : (σ - 1) * dedekindZeta K σ ≠ 0, -, le⟩ :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  have series : LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
    refine .of_re_le_re (s := σ) le ?_
    by_contra diverges
    exact right_ne_zero_of_mul ne_zero (tsum_eq_zero_of_not_summable diverges)
  let F (n : ℕ) := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset
  have card_eq (n) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} = (F n).card :=
    Nat.subtype_card _ fun _ => Set.Finite.mem_toFinset _
  simpa [dedekindZeta, card_eq, cpow_neg] using hasSum_LSeries_sum (F := F)
    (Set.Finite.mem_toFinset _) 1 (ne_zero_of_one_lt_re hs) (by simpa [card_eq] using series)

theorem hasSum_LSeries_weightedVonMangoldt {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ} {C : ℝ}
    (ht : ∀ v (j : ℕ), ‖t v j‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => ∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j)
      (LSeries (fun n => weightedVonMangoldt t n / Real.log n) s) := by
  have coeff (t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ) (n : ℕ) :
      weightedVonMangoldt t n / Real.log n = ∑ x ∈ primePowersOfNorm K n, t x.1 x.2 / x.2 := by
    rw [weightedVonMangoldt, Finset.sum_div]
    refine Finset.sum_congr rfl fun x mem => ?_
    rw [← mem_primePowersOfNorm.1 mem, Nat.cast_pow, Real.log_pow, ← HeightOneSpectrum.logNorm]
    push_cast
    exact mul_div_mul_right _ _ (mod_cast x.1.logNorm_pos.ne')
  have absolute : LSeriesSummable (fun n => weightedVonMangoldt (‖t · ·‖) n / Real.log n) s :=
    (LSeriesSummable_of_isBigO_vonMangoldt
      (isBigO_weightedVonMangoldt (C := C) (by simpa using ht)) hs).div_log
  simp only [coeff] at absolute ⊢
  have pairs := hasSum_LSeries_sum mem_primePowersOfNorm (fun x => t x.1 x.2 / x.2)
    (ne_zero_of_one_lt_re hs) (by simpa using absolute)
  have local_eq (v) : ∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j =
      ∑' j : ℕ+, t v j / j / ((Ideal.absNorm v.asIdeal ^ (j : ℕ) : ℕ) : ℂ) ^ s := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero (by simp)]
    exact tsum_congr fun j => by simp [← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, field]
  simpa only [local_eq] using pairs.prod_fiberwise fun v => (pairs.summable.prod_factor v).hasSum

theorem exp_neg_mul_degree {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : ℂ) :
    exp (-(s * degree (ofIdeal I))) = (Ideal.absNorm I : ℂ) ^ (-s) := by
  simp [degree_ofIdeal hI, cpow_def_of_ne_zero, hI, mul_comm]

variable (K) in
theorem hasSum_exp_neg_mul_degree_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Divisor K =>
      if 0 ≤ a then exp (-(s * degree a)) else 0) (dedekindZeta K s) := by
  have ideals := (hasSum_subtype_iff_of_support_subset (s := {⊥}ᶜ)
    (by simp [ne_zero_of_one_lt_re hs])).2 (hasSum_dedekindZeta K hs)
  refine hasSum_subtype_iff_indicator (s := Set.Ici 0).1 ((bijOn_ofIdeal.equiv _).hasSum_iff.1 ?_)
  exact ideals.congr_fun fun I => exp_neg_mul_degree I.2 s

theorem hasSum_ofLogDeriv_weightedVonMangoldt {c : Divisor K → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1)
    (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a => if 0 ≤ a then c a * exp (-(s * degree a)) else 0)
      (LSeries.ofLogDeriv (weightedVonMangoldt fun v j => c (.single v 1) ^ j) s) := by
  set f := fun a => if 0 ≤ a then c a * exp (-(s * degree a)) else 0
  have summable : Summable f :=
    (hasSum_exp_neg_mul_degree_dedekindZeta K hs).summable.norm.of_norm_bounded fun a => by
    by_cases effective : 0 ≤ a <;> simp [f, effective, hc]
  let t (v) := c (.single v 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have euler : HasProd (1 - t ·) (∑' a, f a)⁻¹ := by
    simpa [t, ← exp_neg_mul_degree (HeightOneSpectrum.ne_bot _)] using
      Finsupp.hasProd_one_sub_of_hasSum summable.hasSum (by simp [map_zero]) fun ha hb => by
        simp [map_add ha hb, mul_add, exp_add, field]
  have small (v) : ‖t v‖ < 1 := by
    grw [norm_mul, hc, one_mul, norm_absNorm_cpow_neg_lt_one v hs]
  let ℓ := LSeries (fun n => weightedVonMangoldt (fun v j => c (.single v 1) ^ j) n / Real.log n) s
  have series : HasSum (fun v => -log (1 - t v)) ℓ := by
    simpa only [← (hasSum_taylorSeries_neg_log (small _)).tsum_eq, ← mul_pow] using!
      hasSum_LSeries_weightedVonMangoldt (t := fun v j => c (.single v 1) ^ j) (C := 1)
        (fun v j => by grw [norm_pow, hc, one_pow]) hs
  have product : HasProd (1 - t ·) (exp ℓ)⁻¹ := by
    simpa [Function.comp_def, exp_neg, exp_log (isUnit_one_sub_of_norm_lt_one (small _)).ne_zero]
      using series.neg.cexp
  exact summable.hasSum_iff.2 (inv_injective (euler.unique product))

variable (K) in
theorem dedekindZeta_eq_ofLogDeriv_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = LSeries.ofLogDeriv (vonMangoldt K ·) s :=
  (hasSum_exp_neg_mul_degree_dedekindZeta K hs).unique <| by
    simpa [funext weightedVonMangoldt_one] using
      hasSum_ofLogDeriv_weightedVonMangoldt (K := K) (c := 1) (by simp) rfl (by simp) hs

end NumberField
