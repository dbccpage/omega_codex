import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas
import Mathlib.NumberTheory.AbelSummation

open NumberField Filter RamanujanSelberg Matrix Complex Asymptotics Topology
open ModelCorollaries.Statement (HasSharpMean primesNormLe)
open ModelCorollaries.Statement.SatoTateLaw₂
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
namespace Sums

theorem den_ne (u : ℝ) : (1 + u * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h

theorem hasDerivAt_expImaginary_log (u : ℝ) {t : ℝ} (h : t ≠ 0) : HasDerivAt (fun t => expImaginary u (Real.log t)) (u * I / t * expImaginary u (Real.log t)) t := by
  have := (((Real.hasDerivAt_log h).const_mul u).ofReal_comp.mul_const I).cexp
  refine this.congr_deriv ?_
  rw [expImaginary]; push_cast; ring

theorem const_isBigO (c : ℂ) : (fun _ : ℝ => c) =O[atTop] fun x => √x * Real.log x ^ 2 :=
  (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    (Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop))))).isBigO

theorem abel (c : ℕ → ℂ) (m : ℂ) (u : ℝ) (h : (fun x : ℝ => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k - m * x) =O[atTop] fun x => √x * Real.log x ^ 2) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, expImaginary u (Real.log k) * c k - m * (x * expImaginary u (Real.log x) / (1 + u * I))) =O[atTop] fun x => √x * Real.log x ^ 2 := by
  obtain ⟨C, C0, hC⟩ := h.exists_pos
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hC.bound.and (eventually_ge_atTop 1))
  set f : ℝ → ℂ := fun t => expImaginary u (Real.log t) with hf
  set A : ℝ → ℂ := fun x => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k with hA
  have a1 := (ha a le_rfl).2
  have i1 : (fun b => f b * (A b - m * b)) =O[atTop] fun x => √x * Real.log x ^ 2 :=
    (IsBigO.of_bound 1 (.of_forall fun b => by simp [hf, hA, norm_expImaginary])).trans h
  have i2 : (fun b => ∫ t in a..b, u * I / t * f t * (A t - m * t)) =O[atTop] fun x => √x * Real.log x ^ 2 := by
    refine .of_bound (2 * |u| * C) ((eventually_ge_atTop a).mono fun b ab => ?_)
    have p (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by rw [Set.uIcc_of_le ab] at ht; linarith [ht.1]
    have g : IntervalIntegrable (fun t => 1 / (2 * √t)) MeasureTheory.volume a b :=
      (continuousOn_const.div (by fun_prop) fun t ht => by have := p t ht; positivity).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le ab (.of_forall fun t ht => ?_) (g.const_mul (2 * |u| * C * Real.log b ^ 2))).trans ?_
    · obtain ⟨k, t1⟩ := ha t ht.1.le
      have t0 : 0 < t := by linarith
      have l := Real.log_nonneg t1
      have s := Real.sqrt_pos.2 t0
      rw [Real.norm_of_nonneg (by positivity)] at k
      have e : ‖u * I / t * f t‖ = |u| / (√t * √t) := by simp [hf, norm_expImaginary, Real.mul_self_sqrt t0.le, abs_of_pos t0]
      rw [norm_mul, e]
      calc _ ≤ |u| / (√t * √t) * (C * (√t * Real.log b ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (k.trans ?_) (by positivity)
            gcongr; exact ht.2
        _ = _ := by field_simp
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => Real.hasDerivAt_sqrt (p t ht).ne') g, Real.norm_of_nonneg (by positivity)]
      have : 0 ≤ 2 * |u| * C * Real.log b ^ 2 * √a := by positivity
      linarith
  refine (((const_isBigO (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, f k * c k - f a * A a + m * (u * I) / (1 + u * I) * (a * f a))).add i1).sub i2).congr'
    ((eventually_ge_atTop a).mono fun b ab => ?_) .rfl
  have p (t : ℝ) (ht : t ∈ Set.Icc a b) : t ≠ 0 := by linarith [ht.1]
  have d (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt f (u * I / t * f t) t := hasDerivAt_expImaginary_log u (p t ht)
  have cd : ContinuousOn (fun t : ℝ => u * I / t * f t) (Set.Icc a b) :=
    (continuousOn_const.div (by fun_prop) fun t ht => ofReal_ne_zero.2 (p t ht)).mul fun t ht => (d t ht).continuousAt.continuousWithinAt
  have k := sum_mul_eq_sub_sub_integral_mul c (f := f) (by linarith) ab (fun t ht => (d t ht).differentiableAt)
    (cd.congr fun t ht => (d t ht).deriv).integrableOn_Icc
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (g := fun t => u * I / t * f t * A t) fun t ht => by rw [(d t (Set.Ioc_subset_Icc_self ht)).deriv],
    ← intervalIntegral.integral_of_le ab] at k
  have j1 : IntervalIntegrable (fun t : ℝ => u * I / t * f t * A t) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ab).2 (integrableOn_mul_sum_Icc c (by linarith) cd.integrableOn_Icc)
  have j2 : IntervalIntegrable (fun t : ℝ => u * I / t * f t * (m * t)) MeasureTheory.volume a b :=
    (cd.mul (by fun_prop)).intervalIntegrable_of_Icc ab
  have j3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => m * (u * I) / (1 + u * I) * (t * f t)) (fun t ht => by
    rw [Set.uIcc_of_le ab] at ht
    refine (((hasDerivAt_id t).ofReal_comp.mul (d t ht)).const_mul _).congr_deriv ?_
    have := den_ne u
    have := ofReal_ne_zero.2 (p t ht)
    simp only [id, ofReal_one]; field_simp) j2
  have s : ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k * c k = ∑ k ∈ Finset.Icc 0 ⌊a⌋₊, f k * c k + ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k := by
    have := Nat.floor_le_floor ab
    rw [← Finset.sum_union (by grind [Finset.disjoint_left])]
    congr 1; grind
  have := den_ne u
  change _ - _ = ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k * c k - m * (b * f b / _)
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub j1 j2, j3, s, k]
  change _ = _ + (_ * A b - _ * A a - _) - _
  field_simp; ring

theorem waves (s : Finset ℝ) : ∀ c : ℝ → ℂ, Tendsto (fun y => ∑ u ∈ s, c u * expImaginary u y) atTop (𝓝 0) → ∀ u ∈ s, c u = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u₀ s n ih =>
    intro c h
    have k (u : ℝ) (hu : u ∈ s) : c u = 0 := by
      by_contra c0
      suffices e : ∀ y, expImaginary u y = expImaginary u₀ y from n (expImaginary_inj e ▸ hu)
      intro y
      have := (h.comp (tendsto_atTop_add_const_right _ y tendsto_id)).sub (h.const_mul (expImaginary u₀ y))
      refine sub_eq_zero.1 ((mul_eq_zero.1 (ih (fun u => c u * (expImaginary u y - expImaginary u₀ y)) ?_ u hu)).resolve_left c0)
      rw [mul_zero, sub_zero] at this
      refine this.congr fun x => ?_
      simp only [Function.comp, id, Finset.mul_sum, ← Finset.sum_sub_distrib, expImaginary_add_right]
      rw [Finset.sum_insert n, ← zero_add (∑ u ∈ s, _ * expImaginary u x)]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    refine (Finset.forall_mem_insert ..).2 ⟨?_, k⟩
    have := h.norm.congr (f₂ := fun _ => ‖c u₀‖) fun y => by
      rw [Finset.sum_insert n, Finset.sum_eq_zero fun u hu => by rw [k u hu, zero_mul], add_zero, norm_mul, norm_expImaginary, mul_one]
    simpa using this

theorem small : (fun x : ℝ => √x * Real.log x ^ 2) =o[atTop] fun x => (x : ℂ) := by
  have := (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO (isLittleO_log_rpow_rpow_atTop 2 one_half_pos)
  refine (this.congr_left fun x => by simp).trans_isBigO (.of_bound 1 ((eventually_ge_atTop 0).mono fun x h => ?_))
  rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt h]; simp

variable {K : Type} [Field K] [NumberField K]

theorem collect (a : Pl K → ℂ) (g : ℕ → ℂ) {x : ℝ} (h : 0 ≤ x) : ∑ᶠ v ∈ primesNormLe K x, g v.asIdeal.absNorm * a v =
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, g k * ∑ v ∈ primes K k with v.asIdeal.absNorm = k, a v := by
  rw [finsum_upTo, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 0 ⌊x⌋₊) (g := fun v => v.asIdeal.absNorm)
    fun v hv => Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_floor (mem_primes.1 hv)⟩]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun v hv => by rw [(Finset.mem_filter.1 hv).2]
  simp only [Finset.mem_filter, mem_primes]
  exact and_congr_left fun e => by simpa [e] using (Nat.le_floor_iff h).1 (Finset.mem_Icc.1 hk).2

theorem add (a b : Pl K → ℂ) (T T' : Multiset ℝ) (h : PrimeSum a T) (k : PrimeSum b T') : PrimeSum (a + b) (T + T') :=
  (IsBigO.add h k).congr_left fun x => by
    simp only [finsum_upTo, Pi.add_apply, add_mul, Finset.sum_add_distrib, Multiset.map_add, Multiset.sum_add]; ring

end Sums
open Sums

theorem s_sums (K : Type) [Field K] [NumberField K] : St_sums K where
  add := add
  congr a b T h e := by
    have z : HasSharpMean (0 : Pl K → ℂ) 0 := by simpa [HasSharpMean] using isBigO_zero _ _
    have k : PrimeSum (b - a) 0 := by
      simpa [HasSharpMean, PrimeSum, lg] using sharp_congr (b := b - a) z (e.mono fun v h => by simp [h])
    simpa using add _ _ _ _ h k
  twist a m u h := by
    refine (abel (fun k => ∑ v ∈ primes K k with v.asIdeal.absNorm = k, a v * lg v) m u
      (IsBigO.congr' h ((eventually_ge_atTop 0).mono fun x p => ?_) .rfl)).congr' ((eventually_ge_atTop 0).mono fun x p => ?_) .rfl
    · simpa [lg] using collect (fun v => a v * lg v) 1 p
    · simp only [← collect _ (fun k => expImaginary u (Real.log k)) p, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, lg, mul_comm (a _) (expImaginary _ _), mul_assoc]
  unique a T T' h k := by
    have t := ((IsBigO.sub k h).trans_isLittleO small).tendsto_div_nhds_zero.comp Real.tendsto_exp_atTop
    have e (S : Multiset ℝ) (p : S ≤ T + T') (f : ℝ → ℂ) : (S.map f).sum = ∑ u ∈ (T + T').toFinset, S.count u * f u := by
      rw [Finset.sum_multiset_map_count, Finset.sum_subset (Multiset.toFinset_subset.2 (Multiset.subset_of_le p)) fun u _ n => by
        rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 n), zero_smul]]
      simp
    have w := waves (T + T').toFinset (fun u => (T.count u - T'.count u) / (1 + u * I)) (t.congr fun y => by
      simp only [Function.comp, sub_sub_sub_cancel_left, e T le_self_add, e T' le_add_self, ← Finset.sum_sub_distrib, Finset.sum_div, Real.log_exp]
      have := ofReal_ne_zero.2 (Real.exp_ne_zero y)
      exact Finset.sum_congr rfl fun u _ => by field_simp)
    ext u
    by_cases m : u ∈ T + T'
    · simpa [den_ne, sub_eq_zero] using w u (Multiset.mem_toFinset.2 m)
    · rw [Multiset.mem_add, not_or] at m
      rw [Multiset.count_eq_zero.2 m.1, Multiset.count_eq_zero.2 m.2]

end GeneralLinearForms.Link.LFunctionPoles₂
