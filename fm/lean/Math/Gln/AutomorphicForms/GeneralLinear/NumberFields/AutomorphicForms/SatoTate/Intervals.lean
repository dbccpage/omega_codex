import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Gln.GaussianModel.Corollaries.SatoTate.LogarithmicWeights

open NumberField Filter MeasureTheory Topology Finset
open ModelCorollaries.Statement (HasMean)
open ModelCorollaries.Statement.SatoTateLaw₂ (primes hasMean_iff tendsto_primes)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.ST.Circ

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

def dens (t : ℝ) : ℝ := √(4 - t ^ 2) / (2 * Real.pi)

@[fun_prop] theorem continuous_dens : Continuous dens := by unfold dens; fun_prop

theorem mean_of_sub {a : NumberFieldPrime K → ℂ} {m : ℂ} (h : HasMean (fun v => a v - m) 0) : HasMean a m := by
  rw [hasMean_iff] at h ⊢
  have k := h.add_const m
  rw [zero_add] at k
  refine k.congr' (((tendsto_card_atTop_atTop.comp (tendsto_primes (E := K))).eventually_gt_atTop 0).mono fun x p => ?_)
  have : (#(primes K x) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem mean_real {a : NumberFieldPrime K → ℝ} {m : ℝ} : HasMean (fun v => (a v : ℂ)) m ↔ Tendsto (fun x => (∑ v ∈ primes K x, a v) / #(primes K x)) atTop (𝓝 m) := by
  rw [hasMean_iff, ← tendsto_ofReal_iff]
  exact tendsto_congr fun x => by push_cast; rfl

theorem mean_squeeze {a : NumberFieldPrime K → ℝ} {lo up : ℕ → NumberFieldPrime K → ℝ} {L U : ℕ → ℝ} {m : ℝ} (h₁ : ∀ k v, lo k v ≤ a v) (h₂ : ∀ k v, a v ≤ up k v)
    (m₁ : ∀ k, HasMean (fun v => (lo k v : ℂ)) (L k)) (m₂ : ∀ k, HasMean (fun v => (up k v : ℂ)) (U k))
    (t₁ : Tendsto L atTop (𝓝 m)) (t₂ : Tendsto U atTop (𝓝 m)) : HasMean (fun v => (a v : ℂ)) m := by
  refine mean_real.2 (tendsto_order.2 ⟨fun b l => ?_, fun b l => ?_⟩)
  · obtain ⟨k, p⟩ := (t₁.eventually_const_lt l).exists
    filter_upwards [(mean_real.1 (m₁ k)).eventually_const_lt p] with x h
    exact h.trans_le (by gcongr; exact h₁ ..)
  · obtain ⟨k, p⟩ := (t₂.eventually_lt_const l).exists
    filter_upwards [(mean_real.1 (m₂ k)).eventually_lt_const p] with x h
    exact lt_of_le_of_lt (by gcongr; exact h₂ ..) h

def trapezoid₂ (x y e : ℝ) (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (e + k * min (t - x) (y - t)))

section
variable (x y e : ℝ) (k : ℕ) (t : ℝ)
theorem continuous_trapezoid₂ : Continuous (trapezoid₂ x y e k) := by unfold trapezoid₂; fun_prop
theorem trapezoid_nonneg₃ : 0 ≤ trapezoid₂ x y e k t := le_max_left ..
theorem trapezoid_le_one : trapezoid₂ x y e k t ≤ 1 := max_le zero_le_one (min_le_left ..)
theorem mem_iff : t ∈ Set.Icc x y ↔ 0 ≤ min (t - x) (y - t) := by simp

theorem trapezoid_le_indicator_Icc : trapezoid₂ x y 0 k t ≤ if t ∈ Set.Icc x y then 1 else 0 := by
  split_ifs with h
  · exact trapezoid_le_one ..
  · rw [mem_iff, not_le] at h
    exact max_le le_rfl ((min_le_right ..).trans (by rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le))

theorem indicator_Icc_le_trapezoid : (if t ∈ Set.Icc x y then 1 else 0) ≤ trapezoid₂ x y 1 k t := by
  split_ifs with h
  · rw [mem_iff] at h
    exact le_max_of_le_right (le_min le_rfl (le_add_of_nonneg_right (by positivity)))
  · exact trapezoid_nonneg₃ ..

theorem tendsto_trapezoid_indicator (hx : t ≠ x) (hy : t ≠ y) : Tendsto (trapezoid₂ x y e · t) atTop (𝓝 (if t ∈ Set.Icc x y then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  split_ifs with h
  · have p : 0 < min (t - x) (y - t) := lt_min (sub_pos.2 (h.1.lt_of_ne hx.symm)) (sub_pos.2 (h.2.lt_of_ne hy))
    filter_upwards [(tendsto_atTop_add_const_left _ e (tendsto_natCast_atTop_atTop.atTop_mul_const p)).eventually_ge_atTop 1] with k q
    rw [trapezoid₂, min_eq_left q, max_eq_right zero_le_one]
  · rw [mem_iff, not_le] at h
    filter_upwards [(tendsto_atBot_add_const_left _ e (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h)).eventually_le_atBot 0] with k q
    rw [trapezoid₂, max_eq_left ((min_le_right ..).trans q)]

variable {x y} in
theorem tendsto_integral {l u : ℝ} (h₁ : l ≤ x) (h₂ : x ≤ y) (h₃ : y ≤ u) :
    Tendsto (fun k => ∫ t in l..u, trapezoid₂ x y e k t * dens t) atTop (𝓝 (∫ t in x..y, dens t)) := by
  have : ∫ t in x..y, dens t = ∫ t in l..u, (if t ∈ Set.Icc x y then 1 else 0) * dens t := by
    have : (fun t => (if t ∈ Set.Icc x y then 1 else 0) * dens t) = (Set.Icc x y).indicator dens := by
      ext t; simp only [Set.indicator, ite_mul, one_mul, zero_mul]; congr
    rw [this, intervalIntegral.integral_of_le h₂, intervalIntegral.integral_of_le (h₁.trans (h₂.trans h₃)), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 (Set.Icc_subset_Icc h₁ h₃)]
  rw [this]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖dens t‖)
    (.of_forall fun k => ((continuous_trapezoid₂ ..).mul continuous_dens).aestronglyMeasurable) (.of_forall fun k => .of_forall fun t _ => ?_)
    (continuous_dens.norm.intervalIntegrable ..) ?_
  · rw [norm_mul, Real.norm_of_nonneg (trapezoid_nonneg₃ ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (trapezoid_le_one ..)
  · filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume y] with t hx hy _
    exact (tendsto_trapezoid_indicator x y e t hx hy).mul_const _
end

theorem arc {b : J → NumberFieldPrime K → ℝ} {l c : ℝ} (H : ∀ h : J → ℝ → ℝ, (∀ i, Continuous (h i)) →
    HasMean (fun v => ((∏ i, h i (b i v) : ℝ) : ℂ)) ((∏ i, c * ∫ t in l..2, h i t * dens t : ℝ) : ℂ)) : Arc b l c := fun x y p => by
  have T e := tendsto_finset_prod univ fun i _ => (tendsto_integral e (p i).1 (p i).2.1 (p i).2.2).const_mul c
  have := mean_squeeze (a := fun v => ∏ i, if b i v ∈ Set.Icc (x i) (y i) then 1 else 0)
    (fun k v => prod_le_prod₀ (fun _ _ => trapezoid_nonneg₃ ..) fun _ _ => trapezoid_le_indicator_Icc ..)
    (fun k v => prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => indicator_Icc_le_trapezoid ..)
    (fun k => H (fun i => trapezoid₂ (x i) (y i) 0 k) fun _ => continuous_trapezoid₂ ..) (fun k => H (fun i => trapezoid₂ (x i) (y i) 1 k) fun _ => continuous_trapezoid₂ ..) (T 0) (T 1)
  convert this using 2 with v
  rw [prod_boole]
  simp only [mem_univ, true_imp_iff]
  · split_ifs <;> simp
  · rfl

end GeneralLinearForms.Link.ST.Circ
