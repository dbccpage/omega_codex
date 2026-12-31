import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.TruncatedTestFunctions

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.TestFunctionTransform
variable {F : Type} [NormedField F] {m : ℕ} {ψ : AddChar F ℂ} {δ e : Fˣ}

def ex (j : ℕ) (i k : Fin (m + 1)) : ℤ := if k.val = 0 then j + 1 - i.val else k.val - i.val
def centre (i k : Fin (m + 1)) : F := if k.val ≠ 0 ∧ i.val = k.val then 1 else 0
def fourierFrequency (i k : Fin (m + 1)) : F := if i.val + 1 = k.val then 1 else 0
def fac (ψ : AddChar F ℂ) (δ e : Fˣ) (j : ℕ) (i k : Fin (m + 1)) (z : F) : ℂ :=
  if ‖z - centre i k‖ ≤ radius δ e (ex j i k) then ψ (-(fourierFrequency i k * z)) else 0
def vol (δ e : Fˣ) (d : ℤ) : ℝ := radius δ e d / √‖δ.val‖

theorem char_sum {ι : Type} (s : Finset ι) (f : ι → F) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]
theorem box_eq (j : ℕ) (x : Mx (m + 1) F) :
    box ψ δ e (m + 1) j x = (∏ i, ∏ k, fac ψ δ e j i k (x i k)) / (∏ d ∈ Finset.range (m - j), vol δ e (-d) : ℝ) := by
  have h : InBox δ e j x ↔ ∀ i k, ‖x i k - centre i k‖ ≤ radius δ e (ex j i k) := forall₂_congr fun i k => by
    by_cases hk : k.val = 0 <;> simp only [hk, centre, ex, one_apply, Pi.sub_apply, Fin.ext_iff] <;> simp [hk]
  unfold box
  split_ifs with hx
  · simp only [fac, h.1 hx, if_true, ← char_sum, Finset.sum_neg_distrib, fourierFrequency, boole_mul]; rfl
  · obtain ⟨i, k, hk⟩ : ∃ i k, ¬ ‖x i k - centre i k‖ ≤ radius δ e (ex j i k) := by simpa only [h, not_forall] using hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)), zero_div]

theorem radius_eq (d : ℤ) : ‖(e * (δ / e ^ 2) ^ d).val‖ = radius δ e d := by simp [radius]
theorem radius_pos (d : ℤ) : 0 < radius δ e d := radius_eq (δ := δ) (e := e) d ▸ norm_pos_iff.2 (Units.ne_zero _)
theorem radius_mul (d : ℤ) : radius δ e d * radius δ e (1 - d) = ‖δ.val‖ := by
  have := norm_pos_iff.2 δ.ne_zero
  have := norm_pos_iff.2 e.ne_zero
  rw [radius, radius, mul_mul_mul_comm, ← zpow_add₀ (by positivity), add_sub_cancel, zpow_one]; field_simp
theorem vol_pos (d : ℤ) : 0 < vol δ e d := div_pos (radius_pos d) (Real.sqrt_pos.2 (norm_pos_iff.2 δ.ne_zero))
theorem vol_mul (d : ℤ) : vol δ e d * vol δ e (1 - d) = 1 := by
  rw [vol, vol, div_mul_div_comm, radius_mul, Real.mul_self_sqrt (norm_nonneg _), div_self (norm_pos_iff.2 δ.ne_zero).ne']

theorem val_neg (k : Fin (m + 1)) : k.val = 0 ∧ (-k).val = 0 ∨ k.val ≠ 0 ∧ (-k).val + k.val = m + 1 := by
  rw [Fin.val_neg]
  have := k.2
  split_ifs with h
  · simp [h]
  · exact .inr ⟨fun e => h (Fin.ext e), by omega⟩
theorem swap {j j' : ℕ} (h : j + j' + 1 = m) (i k : Fin (m + 1)) :
    ex j' i.rev (-k) = 1 - ex j i k ∧ centre i.rev (-k) = (fourierFrequency i k : F) ∧ fourierFrequency i.rev (-k) = (centre i k : F) := by
  have := val_neg k
  have := i.2
  have := k.2
  have := Fin.val_rev i
  refine ⟨?_, if_congr ?_ rfl rfl, if_congr ?_ rfl rfl⟩
  · unfold ex; split_ifs <;> omega
  · omega
  · omega
theorem prod_swap {M : Type} [CommMonoid M] (f : Fin (m + 1) → Fin (m + 1) → M) : ∏ i : Fin (m + 1), ∏ k, f i.rev (-k) = ∏ i, ∏ k, f i k := by
  rw [← Equiv.prod_comp Fin.revPerm fun i => ∏ k, f i k]
  exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp (Equiv.neg _) (f i.rev)

theorem volume_eq {j j' : ℕ} (h : j + j' + 1 = m) :
    (∏ i : Fin (m + 1), ∏ k, vol δ e (ex j i k)) * ∏ d ∈ Finset.range (m - j'), vol δ e (-d) = ∏ d ∈ Finset.range (m - j), vol δ e (-d) := by
  let a (i k : Fin (m + 1)) : ℝ := if k.val = 0 then 1 else vol δ e (k.val - i.val)
  have h1 : ∏ i, ∏ k, a i k = 1 := by
    have p : 0 ≤ ∏ i, ∏ k, a i k := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => by
      simp only [a]; split_ifs; exacts [zero_le_one, (vol_pos _).le]
    refine (pow_eq_one_iff_of_nonneg p two_ne_zero).1 ?_
    rw [sq]
    nth_rewrite 2 [← prod_swap]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
    have := i.2
    have := k.2
    have := Fin.val_rev i
    rcases val_neg k with ⟨b, c⟩ | ⟨b, c⟩
    · simp only [a, b, c, if_true, _root_.mul_one]
    · simp only [a, if_neg b, if_neg (show ¬ (-k).val = 0 by omega)]
      rw [← vol_mul (δ := δ) (e := e) (k.val - i.val)]; congr 2; omega
  have h2 (i : Fin (m + 1)) : ∏ k, vol δ e (ex j i k) = vol δ e (j + 1 - i.val) * ∏ k, a i k := by
    simp [Fin.prod_univ_succ, a, ex]
  simp only [h2, Finset.prod_mul_distrib, h1, _root_.mul_one]
  rw [Fin.prod_univ_eq_prod_range fun i => vol δ e (j + 1 - i), show m + 1 = (j + 1) + (m - j) by omega, Finset.prod_range_add, show m - j' = j + 1 by omega,
    mul_right_comm, ← Finset.prod_range_reflect fun d => vol δ e (-d), ← Finset.prod_mul_distrib, Finset.prod_eq_one, _root_.one_mul]
  · exact Finset.prod_congr rfl fun d _ => by congr 1; omega
  · intro i hi
    have := Finset.mem_range.1 hi
    rw [← vol_mul (δ := δ) (e := e) (j + 1 - i)]; congr 2; omega

variable [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
theorem fac_integral {n j j' : ℕ} (T : Tests n μ ψ δ) (h : j + j' + 1 = m) (i k : Fin (m + 1)) (y : F) :
    ∫ z, fac ψ δ e j i k z * ψ (z * y) ∂μ = vol δ e (ex j i k) * fac ψ⁻¹ δ e j' i.rev (-k) y := by
  obtain ⟨s1, s2, s3⟩ := swap (F := F) h i k
  have b := T.ball (e * (δ / e ^ 2) ^ ex j i k) (centre i k) (y - fourierFrequency i k)
  have c : (centre i k : F) * fourierFrequency i k = 0 := by unfold centre fourierFrequency; split_ifs <;> first | omega | simp
  rw [← integral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet, norm_mul, radius_eq, _root_.mul_sub (centre i k), c, sub_zero] at b
  simp only [fac, s1, s2, s3, AddChar.inv_apply, neg_neg, mul_ite, mul_zero, ite_mul, zero_mul, ← AddChar.map_add_eq_mul]
  refine Eq.trans (congrArg _ (funext fun z => ?_)) (b.trans (if_congr ?_ rfl rfl))
  · rw [Set.indicator_apply]; congr 2; ring
  · rw [← radius_mul (e := e) (ex j i k)]
    exact ⟨fun a => le_of_mul_le_mul_left a (radius_pos _), fun a => mul_le_mul_of_nonneg_left a (radius_pos _).le⟩

end TestFunctionTransform
open TestFunctionTransform

theorem s_transform (h2 : TestFunctionProperties) : St_transform := by
  intro F _ _ _ _ _ μ ψ δ n H hn e j j' h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have T := h2 F μ ψ δ _ H hn
  have := H.haar
  have := H.haarVec (m + 1)
  have h' : j + j' + 1 = m := by omega
  refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, ?_⟩, funext fun g => ?_⟩
  · have this (i k) : ∀ᶠ z : Mx (m + 1) F in 𝓝 x, fac ψ δ e j i k (z i k) = fac ψ δ e j i k (x i k) := by
      filter_upwards [(continuous_apply_apply i k).continuousAt.eventually (IndependentRowsCuts.ball_eventually (x i k) (centre i k) (radius_pos (δ := δ) (e := e) (ex j i k))),
        (H.locallyConstant.comp_continuous (f := fun z : Mx (m + 1) F => -(fourierFrequency i k * z i k)) (by fun_prop)).eventually_eq x] with z a b
      exact if_congr a b rfl
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with z hz
    simp only [box_eq, hz]
  · refine HasCompactSupport.intro (isCompact_univ_pi fun i => isCompact_univ_pi fun k => isCompact_closedBall (centre i k) (radius δ e (ex j i k))) fun x hx => ?_
    obtain ⟨i, k, hk⟩ : ∃ i k, ¬ ‖x i k - centre i k‖ ≤ radius δ e (ex j i k) := by simpa [dist_eq_norm] using hx
    rw [box_eq, Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)), zero_div]
  · have tr (x : Mx (m + 1) F) : ψ (of x * of (turn g)).trace = ∏ i, ∏ k, ψ (x i k * g i.rev (-k)) := by
      simp only [← char_sum]; rfl
    simp only [Function.comp, transform, box_eq, tr, div_mul_eq_mul_div, ← Finset.prod_mul_distrib, integral_div]
    rw [mat, integral_fintype_prod_eq_prod fun i (r : Fin (m + 1) → F) => ∏ k, fac ψ δ e j i k (r k) * ψ (r k * g i.rev (-k)), vec,
      Finset.prod_congr rfl fun i _ => integral_fintype_prod_eq_prod fun k z => fac ψ δ e j i k z * ψ (z * g i.rev (-k))]
    simp only [fac_integral T h', Finset.prod_mul_distrib]
    rw [prod_swap fun i k => fac ψ⁻¹ δ e j' i k (g i k), ← volume_eq h', Complex.ofReal_mul]
    simp only [← Complex.ofReal_prod]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => vol_pos _).ne')

end WeightedShifting
