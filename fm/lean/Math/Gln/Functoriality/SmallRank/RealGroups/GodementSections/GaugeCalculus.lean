import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
section
open MeasureTheory Set
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus

def ph (N : ℕ) (t : ℝ) : ℝ := ((1 + Real.exp t) ^ N)⁻¹

lemma gaugeFactor_pos (N : ℕ) (t : ℝ) : 0 < ph N t := by
  unfold ph; have := Real.exp_pos t; positivity

lemma gauge_ph_le_one (N : ℕ) (t : ℝ) : ph N t ≤ 1 := by
  unfold ph
  apply inv_le_one_of_one_le₀
  apply one_le_pow₀
  have := Real.exp_pos t; linarith

lemma gaugeFactor_add (N K : ℕ) (t : ℝ) : ph (N + K) t = ph N t * ph K t := by
  unfold ph; rw [pow_add, mul_inv]

lemma continuous_gauge_ph (N : ℕ) : Continuous (ph N) := by
  unfold ph
  apply Continuous.inv₀ (by fun_prop)
  intro t; have := Real.exp_pos t; positivity

lemma gauge_ph_antitone (N : ℕ) {s t : ℝ} (h : s ≤ t) : ph N t ≤ ph N s := by
  unfold ph
  have h1 := Real.exp_le_exp.mpr h
  have h2 := Real.exp_pos s
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) N

theorem interlace {n : ℕ} (β ν : ℝ) (hν : |ν| ≤ β) (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    β * ∑ i, |x i| - ν * ∑ i, x i + ν * ∑ j, y j ≤ β * ∑ j, |y j| +
      2 * β * ∑ i, (max (y i.castSucc - x i) 0 + max (x i - y i.succ) 0) := by
  have hb := abs_le.mp hν
  have hP : ∑ i, |x i| - ∑ i, x i + ∑ j, y j - ∑ j, |y j| ≤ 2 * ∑ i, max (y i.castSucc - x i) 0 := by
    have e1 : ∑ j, y j = ∑ i : Fin n, y i.castSucc + y (Fin.last n) := Fin.sum_univ_castSucc y
    have e2 : ∑ j, |y j| = ∑ i : Fin n, |y i.castSucc| + |y (Fin.last n)| :=
      Fin.sum_univ_castSucc (fun j => |y j|)
    have e3 : ∑ i, (|x i| - x i + y i.castSucc - |y i.castSucc|) ≤
        ∑ i, 2 * max (y i.castSucc - x i) 0 := by
      apply Finset.sum_le_sum
      intro i _
      rcases abs_cases (x i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (y i.castSucc) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases max_cases (y i.castSucc - x i) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at e3
    have := le_abs_self (y (Fin.last n))
    linarith
  have hQ : ∑ i, |x i| + ∑ i, x i - ∑ j, y j - ∑ j, |y j| ≤ 2 * ∑ i, max (x i - y i.succ) 0 := by
    have e1 : ∑ j, y j = y 0 + ∑ i : Fin n, y i.succ := Fin.sum_univ_succ y
    have e2 : ∑ j, |y j| = |y 0| + ∑ i : Fin n, |y i.succ| := Fin.sum_univ_succ (fun j => |y j|)
    have e3 : ∑ i, (|x i| + x i - y i.succ - |y i.succ|) ≤ ∑ i, 2 * max (x i - y i.succ) 0 := by
      apply Finset.sum_le_sum
      intro i _
      rcases abs_cases (x i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (y i.succ) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases max_cases (x i - y i.succ) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at e3
    have := neg_abs_le (y 0)
    linarith
  have c0 : 0 ≤ ∑ i, max (y i.castSucc - x i) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have d0 : 0 ≤ ∑ i, max (x i - y i.succ) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  rw [Finset.sum_add_distrib]
  set c := ∑ i, max (y i.castSucc - x i) 0
  set d := ∑ i, max (x i - y i.succ) 0
  set X := ∑ i, |x i|
  set S := ∑ i, x i
  set T := ∑ j, y j
  set Y := ∑ j, |y j|
  have p1 : 0 ≤ (β + ν) / 2 := by linarith [hb.1]
  have p2 : 0 ≤ (β - ν) / 2 := by linarith [hb.2]
  have q1 := mul_le_mul_of_nonneg_left hP p1
  have q2 := mul_le_mul_of_nonneg_left hQ p2
  have q3 : (β + ν) * c ≤ 2 * β * c := mul_le_mul_of_nonneg_right (by linarith [hb.2]) c0
  have q4 : (β - ν) * d ≤ 2 * β * d := mul_le_mul_of_nonneg_right (by linarith [hb.1]) d0
  nlinarith [q1, q2, q3, q4]

def mj (m M t : ℝ) : ℝ :=
  (Iic m).indicator (fun t => Real.exp t * Real.exp (-m)) t + (Ioc m M).indicator (fun _ => (1 : ℝ)) t +
    (Ioi M).indicator (fun t => Real.exp (-t) * Real.exp M) t

lemma integrable_mj {m M : ℝ} : Integrable (mj m M) := by
  unfold mj
  refine Integrable.add (Integrable.add ?_ ?_) ?_
  · rw [integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_Iic m).mul_const _
  · rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp) 
  · rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_neg_Ioi M).mul_const _

lemma integral_mj_eq_two_add_sub {m M : ℝ} (h : m ≤ M) : ∫ t, mj m M t = 2 + (M - m) := by
  unfold mj
  have i1 : Integrable ((Iic m).indicator (fun t => Real.exp t * Real.exp (-m))) := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_Iic m).mul_const _
  have i2 : Integrable ((Ioc m M).indicator (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  have i3 : Integrable ((Ioi M).indicator (fun t => Real.exp (-t) * Real.exp M)) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_neg_Ioi M).mul_const _
  rw [integral_add (f := fun t => (Iic m).indicator (fun t => Real.exp t * Real.exp (-m)) t +
      (Ioc m M).indicator (fun _ => (1 : ℝ)) t) (i1.add i2) i3, integral_add i1 i2, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    integral_mul_const, integral_mul_const, integral_exp_Iic, integral_exp_neg_Ioi]
  simp [Real.volume_real_Ioc_of_le h, ← Real.exp_add]
  ring

lemma ph_one_mul_ph_one_le_mj (u v t : ℝ) : ph 1 (u - t) * ph 1 (t - v) ≤ mj (min u v) (max u v) t := by
  have a0 := gaugeFactor_pos 1 (u - t)
  have b0 := gaugeFactor_pos 1 (t - v)
  have a1 := gauge_ph_le_one 1 (u - t)
  have b1 := gauge_ph_le_one 1 (t - v)
  have ha : ph 1 (u - t) ≤ Real.exp (t - u) := by
    unfold ph
    rw [pow_one, show t - u = -(u - t) by ring, Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _); linarith
  have hb : ph 1 (t - v) ≤ Real.exp (v - t) := by
    unfold ph
    rw [pow_one, show v - t = -(t - v) by ring, Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _); linarith
  have hmM : min u v ≤ max u v := min_le_max
  unfold mj
  by_cases h1 : t ≤ min u v
  · have h2 : ¬ (min u v < t) := not_lt.mpr h1
    have h3 : ¬ (max u v < t) := not_lt.mpr (h1.trans hmM)
    simp only [indicator, mem_Iic, mem_Ioc, mem_Ioi, h1, h2, h3, if_true, if_false, false_and, add_zero]
    rw [← Real.exp_add]
    calc _ ≤ ph 1 (u - t) * 1 := by gcongr
      _ ≤ Real.exp (t - u) := by linarith
      _ ≤ _ := Real.exp_le_exp.mpr (by have := min_le_left u v; linarith)
  · by_cases h2 : t ≤ max u v
    · have h3 : ¬ (max u v < t) := not_lt.mpr h2
      have h4 : min u v < t := not_le.mp h1
      simp only [indicator, mem_Iic, mem_Ioc, mem_Ioi, h1, h2, h3, h4, if_true, if_false, and_self,
        zero_add, add_zero]
      nlinarith
    · have h3 : max u v < t := not_le.mp h2
      simp only [indicator, mem_Iic, mem_Ioc, mem_Ioi, h1, h2, h3, if_true, if_false, and_false,
        zero_add, add_zero]
      rw [← Real.exp_add]
      calc _ ≤ 1 * ph 1 (t - v) := by gcongr
        _ ≤ Real.exp (v - t) := by linarith
        _ ≤ _ := Real.exp_le_exp.mpr (by have := le_max_right u v; linarith)

lemma ph_sub_mul_ph_sub_le (K : ℕ) (u v t : ℝ) :
    ph K (u - t) * ph K (t - v) ≤ ph K (u - v) := by
  unfold ph
  rw [← mul_inv, ← mul_pow]
  have h1 := Real.exp_pos (u - t)
  have h2 := Real.exp_pos (t - v)
  have h3 : Real.exp (u - v) = Real.exp (u - t) * Real.exp (t - v) := by
    rw [← Real.exp_add]; congr 1; ring
  apply inv_anti₀ (by have := Real.exp_pos (u - v); positivity)
  apply pow_le_pow_left₀ (by have := Real.exp_pos (u - v); positivity)
  rw [h3]; nlinarith

theorem integral_gaugeFactor_mul_le (N : ℕ) (u v : ℝ) : Integrable (fun t => ph (N + 1) (u - t) * ph (N + 1) (t - v)) ∧
    ∫ t, ph (N + 1) (u - t) * ph (N + 1) (t - v) ≤ ph N (u - v) * (2 + |u - v|) := by
  have hle : ∀ t, ph (N + 1) (u - t) * ph (N + 1) (t - v) ≤ ph N (u - v) * mj (min u v) (max u v) t := by
    intro t
    rw [gaugeFactor_add, gaugeFactor_add]
    have h1 := ph_sub_mul_ph_sub_le N u v t
    have h2 := ph_one_mul_ph_one_le_mj u v t
    have p1 := gaugeFactor_pos 1 (u - t)
    have p2 := gaugeFactor_pos 1 (t - v)
    have p3 := gaugeFactor_pos N (u - t)
    have p4 := gaugeFactor_pos N (t - v)
    calc _ = (ph N (u - t) * ph N (t - v)) * (ph 1 (u - t) * ph 1 (t - v)) := by ring
      _ ≤ ph N (u - v) * mj (min u v) (max u v) t := by
        apply mul_le_mul h1 h2 (by positivity) (gaugeFactor_pos _ _).le
  have hc : Continuous fun t => ph (N + 1) (u - t) * ph (N + 1) (t - v) :=
    ((continuous_gauge_ph _).comp (by fun_prop)).mul ((continuous_gauge_ph _).comp (by fun_prop))
  have hi : Integrable fun t => ph N (u - v) * mj (min u v) (max u v) t := integrable_mj.const_mul _
  have hI : Integrable (fun t => ph (N + 1) (u - t) * ph (N + 1) (t - v)) := by
    refine hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_pos (gaugeFactor_pos _ _) (gaugeFactor_pos _ _)).le]
    exact hle t
  refine ⟨hI, ?_⟩
  calc _ ≤ ∫ t, ph N (u - v) * mj (min u v) (max u v) t := integral_mono hI hi hle
    _ = _ := by
      rw [integral_const_mul, integral_mj_eq_two_add_sub min_le_max, max_sub_min_eq_abs']

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open MeasureTheory Set
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
variable {n : ℕ}

def ker (N : ℕ) (y : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, (ph N (y i.castSucc - x i) * ph N (x i - y i.succ))
def wt (β ν : ℝ) (y : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (β * ∑ i, |x i| - ν * ∑ i, x i + ν * ∑ j, y j)

lemma ker_pos (N : ℕ) (y : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : 0 < ker N y x :=
  Finset.prod_pos fun _ _ => mul_pos (gaugeFactor_pos _ _) (gaugeFactor_pos _ _)

lemma wt_pos (β ν : ℝ) (y : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : 0 < wt β ν y x := Real.exp_pos _

lemma ker_continuous (N : ℕ) (y : Fin (n + 1) → ℝ) : Continuous (ker N y) := by
  unfold ker
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_gauge_ph _).comp (by fun_prop)).mul ((continuous_gauge_ph _).comp (by fun_prop))

lemma wt_continuous (β ν : ℝ) (y : Fin (n + 1) → ℝ) : Continuous (wt β ν y) := by
  unfold wt
  have : Continuous fun x : Fin n → ℝ => ∑ i, |x i| :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).abs
  fun_prop

lemma exp_mul_gaugeFactor_le (N K : ℕ) (z : ℝ) : Real.exp (K * max z 0) * ph (N + K) z ≤ ph N z := by
  have h1 : Real.exp (K * max z 0) * ph K z ≤ 1 := by
    rw [Real.exp_nat_mul]
    unfold ph
    have e := Real.exp_pos z
    have h2 : Real.exp (max z 0) ≤ 1 + Real.exp z := by
      rcases max_cases z 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp <;> linarith
    rw [← div_eq_mul_inv]
    apply div_le_one_of_le₀ _ (by positivity)
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 K
  rw [gaugeFactor_add]
  have := gaugeFactor_pos N z
  calc _ = ph N z * (Real.exp (K * max z 0) * ph K z) := by ring
    _ ≤ ph N z * 1 := by gcongr
    _ = _ := mul_one _

theorem wt_mul_ker_le (β ν : ℝ) (hν : |ν| ≤ β) (N K : ℕ) (hK : 2 * β ≤ K) (y : Fin (n + 1) → ℝ) (x : Fin n → ℝ) :
    wt β ν y x * ker (N + K) y x ≤ Real.exp (β * ∑ j, |y j|) * ker N y x := by
  have hi := interlace β ν hν x y
  set S := ∑ i, (max (y i.castSucc - x i) 0 + max (x i - y i.succ) 0) with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have h1 : wt β ν y x ≤ Real.exp (β * ∑ j, |y j|) * Real.exp (K * S) := by
    unfold wt
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hK S0
    linarith
  have h2 : Real.exp (K * S) * ker (N + K) y x ≤ ker N y x := by
    rw [hS, Finset.mul_sum, Real.exp_sum]
    unfold ker
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _
      have := gaugeFactor_pos (N + K) (y i.castSucc - x i)
      have := gaugeFactor_pos (N + K) (x i - y i.succ)
      positivity
    · intro i _
      rw [mul_add, Real.exp_add]
      have a := exp_mul_gaugeFactor_le N K (y i.castSucc - x i)
      have b := exp_mul_gaugeFactor_le N K (x i - y i.succ)
      calc _ = (Real.exp (K * max (y i.castSucc - x i) 0) * ph (N + K) (y i.castSucc - x i)) *
            (Real.exp (K * max (x i - y i.succ) 0) * ph (N + K) (x i - y i.succ)) := by ring
        _ ≤ _ := mul_le_mul a b (by have := gaugeFactor_pos (N + K) (x i - y i.succ); positivity) (gaugeFactor_pos _ _).le
  have k0 := ker_pos (N + K) y x
  calc _ ≤ (Real.exp (β * ∑ j, |y j|) * Real.exp (K * S)) * ker (N + K) y x := by gcongr
    _ = Real.exp (β * ∑ j, |y j|) * (Real.exp (K * S) * ker (N + K) y x) := by ring
    _ ≤ _ := by gcongr

theorem ker_int (N : ℕ) (y : Fin (n + 1) → ℝ) : Integrable (ker (N + 1) y) ∧
    ∫ x, ker (N + 1) y x ≤ ∏ i : Fin n, (ph N (y i.castSucc - y i.succ) * (2 + |y i.castSucc - y i.succ|)) := by
  have hI : Integrable (ker (N + 1) y) := by
    unfold ker
    have h := Integrable.fintype_prod (E := ℝ) (μ := fun _ => volume)
      (f := fun (i : Fin n) t => ph (N + 1) (y i.castSucc - t) * ph (N + 1) (t - y i.succ)) fun i => (integral_gaugeFactor_mul_le N _ _).1
    rw [← volume_pi] at h
    exact h
  refine ⟨hI, ?_⟩
  unfold ker
  rw [integral_fintype_prod_volume_eq_prod (f := fun (i : Fin n) t => ph (N + 1) (y i.castSucc - t) * ph (N + 1) (t - y i.succ))]
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg fun t => (mul_pos (gaugeFactor_pos _ _) (gaugeFactor_pos _ _)).le
  · intro i _
    exact (integral_gaugeFactor_mul_le N _ _).2

theorem torus (β ν : ℝ) (hν : |ν| ≤ β) (N K : ℕ) (hK : 2 * β ≤ K) (y : Fin (n + 1) → ℝ) :
    Integrable (fun x => wt β ν y x * ker (N + 1 + K) y x) ∧
    ∫ x, wt β ν y x * ker (N + 1 + K) y x ≤ Real.exp (β * ∑ j, |y j|) *
      ∏ i : Fin n, (ph N (y i.castSucc - y i.succ) * (2 + |y i.castSucc - y i.succ|)) := by
  have hk := ker_int N y
  have hc : Continuous fun x => wt β ν y x * ker (N + 1 + K) y x :=
    (wt_continuous _ _ _).mul (ker_continuous _ _)
  have hi : Integrable fun x => Real.exp (β * ∑ j, |y j|) * ker (N + 1) y x := hk.1.const_mul _
  have hle := wt_mul_ker_le (n := n) β ν hν (N + 1) K hK y
  have hI : Integrable (fun x => wt β ν y x * ker (N + 1 + K) y x) := by
    refine hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _ _ _) (ker_pos _ _ _)).le]
    exact hle x
  refine ⟨hI, ?_⟩
  calc _ ≤ ∫ x, Real.exp (β * ∑ j, |y j|) * ker (N + 1) y x := integral_mono hI hi hle
    _ = Real.exp (β * ∑ j, |y j|) * ∫ x, ker (N + 1) y x := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hk.2 (Real.exp_pos _).le

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open MeasureTheory Set
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
variable {n : ℕ}

lemma ph_antitone_exponent {N N' : ℕ} (h : N' ≤ N) (t : ℝ) : ph N t ≤ ph N' t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gaugeFactor_add]
  have := gaugeFactor_pos N' t
  have h1 := gauge_ph_le_one d t
  nlinarith

lemma ph_eq_ph_one_pow (M : ℕ) (t : ℝ) : ph M t = ph 1 t ^ M := by
  unfold ph; rw [pow_one, inv_pow]

lemma two_add_abs_le {ε : ℝ} (hε : 0 < ε) (L : ℝ) : 2 + |L| ≤ (2 + 1 / ε) * Real.exp (ε * |L|) := by
  have h1 := Real.add_one_le_exp (ε * |L|)
  have h2 := abs_nonneg L
  have h3 : 0 < 1 / ε := by positivity
  calc 2 + |L| ≤ (2 + 1 / ε) * (ε * |L| + 1) := by
        have : (2 + 1 / ε) * (ε * |L| + 1) = 2 + |L| + (2 * ε * |L| + 1 / ε) := by
          field_simp; ring
        rw [this]
        have : 0 ≤ 2 * ε * |L| := by positivity
        linarith
    _ ≤ _ := by gcongr

lemma one_add_exp_mul (A B : ℝ) : 1 + Real.exp (A + B) ≤ (1 + Real.exp A) * (1 + Real.exp B) := by
  rw [Real.exp_add]
  have := Real.exp_pos A
  have := Real.exp_pos B
  nlinarith

lemma nat_root (Y : ℕ → ℝ) (i m : ℕ) : 1 + Real.exp (Y i - Y (i + m + 1)) ≤
    ∏ k ∈ Finset.Ico i (i + m + 1), (1 + Real.exp (Y k - Y (k + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + (m + 1) + 1 = (i + m + 1) + 1 by ring, Finset.prod_Ico_succ_top (by omega)]
    have h := one_add_exp_mul (Y i - Y (i + m + 1)) (Y (i + m + 1) - Y (i + m + 1 + 1))
    rw [show Y i - Y (i + m + 1) + (Y (i + m + 1) - Y (i + m + 1 + 1)) = Y i - Y (i + m + 1 + 1) by ring] at h
    refine h.trans ?_
    have := Real.exp_pos (Y (i + m + 1) - Y (i + m + 1 + 1))
    gcongr

lemma pair_le (y : Fin (n + 1) → ℝ) {a b : Fin (n + 1)} (h : a < b) :
    1 + Real.exp (y a - y b) ≤ ∏ k : Fin n, (1 + Real.exp (y k.castSucc - y k.succ)) := by
  set Y : ℕ → ℝ := fun k => if h : k < n + 1 then y ⟨k, h⟩ else 0 with hY
  have e1 : ∀ k : Fin (n + 1), Y k = y k := fun k => by
    show (if h : (k : ℕ) < n + 1 then y ⟨k, h⟩ else 0) = y k
    rw [dif_pos k.isLt]
  have e2 : ∀ k : Fin n, (1 + Real.exp (y k.castSucc - y k.succ)) =
      (fun k : ℕ => 1 + Real.exp (Y k - Y (k + 1))) k := by
    intro k
    have a1 := e1 k.castSucc
    have a2 := e1 k.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at a1 a2
    simp only [a1, a2]
  have hF : ∀ k : ℕ, (1 : ℝ) ≤ 1 + Real.exp (Y k - Y (k + 1)) := fun k => by
    have := Real.exp_pos (Y k - Y (k + 1)); linarith
  rw [Finset.prod_congr rfl fun k _ => e2 k, Fin.prod_univ_eq_prod_range
    (fun k : ℕ => 1 + Real.exp (Y k - Y (k + 1))) n]
  have hab : a.val < b.val := h
  obtain ⟨m, hm⟩ : ∃ m, b.val = a.val + m + 1 := ⟨b.val - a.val - 1, by omega⟩
  have h1 := nat_root Y a.val m
  rw [← hm, e1, e1] at h1
  refine h1.trans ?_
  have hsub : Finset.Ico a.val b.val ⊆ Finset.range n := by
    intro k hk
    have := b.isLt
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.prod_sdiff hsub]
  have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.range n \ Finset.Ico a.val b.val, (1 + Real.exp (Y k - Y (k + 1))) := by
    have := Finset.prod_le_prod₀ (s := Finset.range n \ Finset.Ico a.val b.val) (f := fun _ => (1 : ℝ))
      (g := fun k => 1 + Real.exp (Y k - Y (k + 1))) (fun _ _ => zero_le_one) (fun k _ => hF k)
    simpa using this
  have h3 : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico a.val b.val, (1 + Real.exp (Y k - Y (k + 1))) :=
    Finset.prod_nonneg fun k _ => by linarith [hF k]
  nlinarith

lemma prod_ph_one_consecutive_le (y : Fin (n + 1) → ℝ) {a b : Fin (n + 1)} (h : a < b) :
    ∏ k : Fin n, ph 1 (y k.castSucc - y k.succ) ≤ ph 1 (y a - y b) := by
  have h1 := pair_le y h
  unfold ph
  simp only [pow_one]
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (by have := Real.exp_pos (y a - y b); positivity) h1

theorem roots {ι : Type} [Fintype ι] (f : ι → Fin (n + 1) × Fin (n + 1)) (hf : ∀ p, (f p).1 < (f p).2)
    (M : ℕ) (y : Fin (n + 1) → ℝ) :
    ∏ k : Fin n, ph (M * Fintype.card ι) (y k.castSucc - y k.succ) ≤ ∏ p, ph M (y (f p).1 - y (f p).2) := by
  have h0 : ∀ k : Fin n, ph (M * Fintype.card ι) (y k.castSucc - y k.succ) =
      (ph 1 (y k.castSucc - y k.succ) ^ M) ^ Fintype.card ι := fun k => by
    rw [ph_eq_ph_one_pow, pow_mul]
  rw [Finset.prod_congr rfl fun k _ => h0 k, Finset.prod_pow, Finset.prod_pow]
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro _ _
    exact pow_nonneg (Finset.prod_nonneg fun k _ => (gaugeFactor_pos _ _).le) _
  · intro p _
    rw [ph_eq_ph_one_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => (gaugeFactor_pos _ _).le) (prod_ph_one_consecutive_le y (hf p)) M

lemma sum_abs_simple (y : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, |y k.castSucc - y k.succ| ≤ 2 * ∑ j, |y j| := by
  have e1 : ∑ j, |y j| = ∑ i : Fin n, |y i.castSucc| + |y (Fin.last n)| :=
    Fin.sum_univ_castSucc (fun j => |y j|)
  have e2 : ∑ j, |y j| = |y 0| + ∑ i : Fin n, |y i.succ| := Fin.sum_univ_succ (fun j => |y j|)
  have h : ∑ k : Fin n, |y k.castSucc - y k.succ| ≤ ∑ k : Fin n, (|y k.castSucc| + |y k.succ|) :=
    Finset.sum_le_sum fun k _ => abs_sub _ _
  rw [Finset.sum_add_distrib] at h
  have := abs_nonneg (y 0)
  have := abs_nonneg (y (Fin.last n))
  linarith

theorem gauge (β ν ε : ℝ) (hν : |ν| ≤ β) (hε : 0 < ε) (M : ℕ) {ι : Type} [Fintype ι]
    (f : ι → Fin (n + 1) × Fin (n + 1)) (hf : ∀ p, (f p).1 < (f p).2) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ N, N₀ ≤ N → ∀ y : Fin (n + 1) → ℝ,
      Integrable (fun x => wt β ν y x * ker N y x) ∧
      ∫ x, wt β ν y x * ker N y x ≤
        C * Real.exp ((β + ε) * ∑ j, |y j|) * ∏ p, ph M (y (f p).1 - y (f p).2) := by
  set K := ⌈2 * β⌉₊
  have hK : 2 * β ≤ K := Nat.le_ceil _
  have hε2 : 0 < ε / 2 := by positivity
  refine ⟨M * Fintype.card ι + 1 + K, (2 + 1 / (ε / 2)) ^ n, by positivity, fun N hN y => ?_⟩
  obtain ⟨N', rfl, hN'⟩ : ∃ N', N = N' + 1 + K ∧ M * Fintype.card ι ≤ N' :=
    ⟨N - 1 - K, by omega, by omega⟩
  obtain ⟨hI, hle⟩ := torus β ν hν N' K hK y
  refine ⟨hI, hle.trans ?_⟩
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ i : Fin n, ph N' (y i.castSucc - y i.succ) ≤ ∏ p, ph M (y (f p).1 - y (f p).2) :=
    (Finset.prod_le_prod₀ (fun _ _ => (gaugeFactor_pos _ _).le) fun k _ => ph_antitone_exponent hN' _).trans (roots f hf M y)
  have h2 : ∏ i : Fin n, (2 + |y i.castSucc - y i.succ|) ≤
      (2 + 1 / (ε / 2)) ^ n * Real.exp (ε * ∑ j, |y j|) := by
    calc _ ≤ ∏ i : Fin n, ((2 + 1 / (ε / 2)) * Real.exp (ε / 2 * |y i.castSucc - y i.succ|)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => two_add_abs_le hε2 _
      _ = (2 + 1 / (ε / 2)) ^ n * Real.exp (ε / 2 * ∑ k : Fin n, |y k.castSucc - y k.succ|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum, Real.exp_sum]
          simp
      _ ≤ _ := by
          have h7 := mul_le_mul_of_nonneg_left (sum_abs_simple y) hε2.le
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
  have h3 : 0 ≤ ∏ i : Fin n, ph N' (y i.castSucc - y i.succ) := Finset.prod_nonneg fun _ _ => (gaugeFactor_pos _ _).le
  have h4 : 0 ≤ ∏ i : Fin n, (2 + |y i.castSucc - y i.succ|) := Finset.prod_nonneg fun _ _ => by positivity
  have h5 : 0 ≤ ∏ p, ph M (y (f p).1 - y (f p).2) := Finset.prod_nonneg fun _ _ => (gaugeFactor_pos _ _).le
  have h6 := mul_le_mul h1 h2 h4 h5
  calc _ ≤ Real.exp (β * ∑ j, |y j|) * ((∏ p, ph M (y (f p).1 - y (f p).2)) *
        ((2 + 1 / (ε / 2)) ^ n * Real.exp (ε * ∑ j, |y j|))) := by gcongr
    _ = _ := by rw [add_mul, Real.exp_add]; ring

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def ps (b : Bool) (x : 𝕜) : ℂ := Complex.exp ((if b then 1 else -1) * (2 * Real.pi * Complex.I * (dk 𝕜 * RCLike.re x : ℝ)))
def ab (x : 𝕜) (s : ℂ) : ℂ := (‖x‖ : ℂ) ^ ((dk 𝕜 : ℂ) * s)
def dt (g : G 𝕜 n) : 𝕜 := g.val.det
def ft {ι : Type} [Fintype ι] (b : Bool) (Φ : (ι → 𝕜) → ℂ) (y : ι → 𝕜) : ℂ :=
  (dk 𝕜 : ℂ) ^ Fintype.card ι * ∫ x, Φ x * ps b (x ⬝ᵥ y)
def matrixFourierTransform (b : Bool) (Φ : (Fin n → Fin m → 𝕜) → ℂ) (y : Fin n → Fin m → 𝕜) : ℂ :=
  (dk 𝕜 : ℂ) ^ (n * m) * ∫ x, Φ x * ps b (∑ i, x i ⬝ᵥ y i)
structure CF (𝕜 : Type) [RCLike 𝕜] where
  I : Type
  [mon : AddCommMonoid I]
  ch : I → ℂ → 𝕜 → ℂ
  gam : I → ℂ → ℂ
  qc : ∀ i u, IsQuasiCharacter₂ (ch i u)
  add : ∀ i j u v x, x ≠ 0 → ch (i + j) (u + v) x = ch i u x * ch j v x
  sh : ∀ i u x, x ≠ 0 → ch i u x = ch i 0 x * ab x u
  nm : ∀ i x, x ≠ 0 → ‖ch i 0 x‖ = 1
  ms : ∀ i u, Measurable (ch i u)
  hol : ∀ i, DifferentiableOn ℂ (gam i) {s | 0 < s.re ∧ s.re < 1}
  tate : ∀ i (s : ℂ) (φ : SchwartzMap (Fin 1 → 𝕜) ℂ), 0 < s.re → s.re < 1 →
    ∫ x : 𝕜, ft true φ (fun _ => x) * (ch i s x)⁻¹ = gam i s * ∫ x : 𝕜, φ (fun _ => x) * ch i (s - 1) x
attribute [instance] CF.mon
variable (𝕜 n) in
def μG : Measure (G 𝕜 n) := Measure.haar
abbrev NP (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def uN (Y : NP n → 𝕜) : G 𝕜 n := toGL (of fun a c => if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0)
def dg (t : Fin n → ℝ) : G 𝕜 n := toGL (diagonal fun i => ((Real.exp (t i) : ℝ) : 𝕜))
variable (𝕜 n) in
def νS : Measure (G 𝕜 n) := (((volume : Measure (Fin n → ℝ)).withDensity fun t =>
  ENNReal.ofReal (Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)))).prod (hm (MaximalCompactGL 𝕜 n))).map fun p => dg p.1 * p.2.1
def tr (g : G 𝕜 n) : G 𝕜 n := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← transpose_mul, ← Units.val_mul]; simp,
  by rw [← transpose_mul, ← Units.val_mul]; simp⟩
def contragredientWhittaker (W : G 𝕜 n → ℂ) (g : G 𝕜 n) : ℂ := W (SymplecticTransfer.Jn n 𝕜 * tr g)
def em (h : G 𝕜 n) : G 𝕜 (n + 1) := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h
def lr (h : G 𝕜 n) : Fin n → 𝕜 := SymplecticTransfer.eA n 𝕜 ᵥ* h.val
def IsUnipotentEquivariant (b : Bool) (W : G 𝕜 n → ℂ) : Prop := ∀ u, SymplecticTransfer.UniT u → ∀ g, W (u * g) = ps b (SymplecticTransfer.supA u.val) * W g
def gg (β : ℝ) (N : ℕ) (g : G 𝕜 n) : ℝ := (∏ a, dI g a ^ (dk 𝕜 * (rhoB n a).re) * max (dI g a) (dI g a)⁻¹ ^ (dk 𝕜 * β)) *
  ∏ p : NP n, ((1 + dI g p.1.1 / dI g p.1.2) ^ N)⁻¹
structure WhittakerWithSharpGauge (b : Bool) (α : ℝ) (W : G 𝕜 n → ℂ) : Prop where
  cont : Continuous W
  ne : IsUnipotentEquivariant b W
  bd : ∀ ε > (0 : ℝ), ∀ N, ∃ C : ℝ, ∀ g, ‖W g‖ ≤ C * gg (α + ε) N g
def hy (h : G 𝕜 n) (y : Fin n → 𝕜) (g : G 𝕜 (n + 1)) : Fin n → Fin (n + 1) → 𝕜 :=
  (of (fun r => (Fin.snoc (h.val r) (y r) : Fin (n + 1) → 𝕜)) * g.val : Matrix (Fin n) (Fin (n + 1)) 𝕜)
def God (b : Bool) (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) : ℂ :=
  χ (dt g) * ab (dt g) (n / 2) * ∫ h, (∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ * (χ (dt h) * ab (dt h) ((n - 1) / 2)) ∂μG 𝕜 n
def GodementSection (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) : ℂ :=
  χ (dt g) * ab (dt g) (n / 2) * ∫ h, Φ (hy h 0 g) * W h⁻¹ * (χ (dt h) * ab (dt h) ((n + 1) / 2)) ∂μG 𝕜 n
abbrev SchwartzMatrixSpace (𝕜 : Type) [RCLike 𝕜] (n m : ℕ) := SchwartzMap (Fin n → Fin m → 𝕜) ℂ
abbrev Tw (𝕜 : Type) [RCLike 𝕜] := ∀ j : ℕ, SchwartzMatrixSpace 𝕜 j (j + 1)
def GodementTower (C : CF 𝕜) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) : ∀ n, G 𝕜 n → ℂ
  | 0 => fun _ => 1
  | n + 1 => God b (C.ch (i n) (μ n)) (GodementTower C b Φ i μ n) (Φ n)
def IteratedGodementSection (C : CF 𝕜) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) : ∀ n, G 𝕜 n → ℂ
  | 0 => fun _ => 1
  | n + 1 => GodementSection (C.ch (i n) (μ n)) (IteratedGodementSection C Φ i μ n) (Φ n)
def AdjacentRankRankinSelbergIntegral (s : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) : ℂ := ∫ h, W (em h) * w h * ab (dt h) (s - 1 / 2) ∂νS 𝕜 n
def EqualRankRankinSelbergIntegral (s : ℂ) (W w : G 𝕜 n → ℂ) (Θ : (Fin n → 𝕜) → ℂ) : ℂ := ∫ h, W h * w h * Θ (lr h) * ab (dt h) s ∂νS 𝕜 n
def AdjacentRankFunctionalEquation (s c : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) : Prop := ∀ g,
  AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (SymplecticTransfer.rt g W)) (contragredientWhittaker w) = c * AdjacentRankRankinSelbergIntegral s (SymplecticTransfer.rt g W) w
def EqualRankFunctionalEquation₂ (s c : ℂ) (W w : G 𝕜 n → ℂ) : Prop := ∀ g (Θ : SchwartzMap (Fin n → 𝕜) ℂ),
  EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker (SymplecticTransfer.rt g w)) (ft true Θ) = c * EqualRankRankinSelbergIntegral s W (SymplecticTransfer.rt g w) Θ
def GodementJacquetEquation (χ : 𝕜 → ℂ) (c : ℂ) (W : G 𝕜 n → ℂ) : Prop := ∀ g (Θ : SchwartzMatrixSpace 𝕜 n n),
  ∫ x, matrixFourierTransform true Θ x.val * W (g * tr x) * ((χ (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n =
    c * ∫ x, Θ x.val * W (g * x) * (χ (dt x) * ab (dt x) ((n - 1) / 2)) ∂μG 𝕜 n
def Sg (σ : ℂ) (W : G 𝕜 n → ℂ) : Prop := ∀ g, W (-g) = σ * W g
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsMeasurableUnipotentInvariant (F : G 𝕜 n → ℝ≥0∞) : Prop := Measurable F ∧ ∀ u, SymplecticTransfer.UniT u → ∀ g, F (u * g) = F g
def IsLowerBorelSection (χ : Fin n → 𝕜 → ℂ) (f : G 𝕜 n → ℂ) : Prop := Continuous f ∧ ∀ b g : G 𝕜 n, b.valᵀ.BlockTriangular id →
  f (b * g) = (∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a)) * f g
def LowerBorelJacquetIntegral (b : Bool) (f : G 𝕜 n → ℂ) (g : G 𝕜 n) : ℂ := ∫ Y : NP n → 𝕜, f (uN Y * g) * ps (!b) (SymplecticTransfer.supA (uN Y).val)
def Sh (μ : ℕ → ℂ) (n : ℕ) : Prop := ∀ a b, a < b → b < n → (μ a).re < (μ b).re ∧ (μ b).re < (μ a).re + 1
end
def IwasawaMeasureFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), SFinite (νS 𝕜 n) ∧
  (∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : G 𝕜 n → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g ∂μG 𝕜 n = c * ∫⁻ x, ∫⁻ Y : NP n → 𝕜, f (uN Y * x) ∂volume ∂νS 𝕜 n) ∧
  (∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : (Fin n → Fin n → 𝕜) → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g.val * ENNReal.ofReal (‖dt g‖ ^ (dk 𝕜 * n)) ∂μG 𝕜 n = c * ∫⁻ x, f x) ∧
  (μG 𝕜 n).IsMulRightInvariant ∧ (μG 𝕜 n).IsInvInvariant ∧ (μG 𝕜 n).map tr = μG 𝕜 n ∧
  (∀ F, IsMeasurableUnipotentInvariant F → (∀ x, ∫⁻ g, F (g * x) ∂νS 𝕜 n = ∫⁻ g, F g ∂νS 𝕜 n) ∧ ∫⁻ g, F (SymplecticTransfer.Jn n 𝕜 * tr g) ∂νS 𝕜 n = ∫⁻ g, F g ∂νS 𝕜 n) ∧
  ∀ F : G 𝕜 n → ℂ, Measurable F → (∀ u, SymplecticTransfer.UniT u → ∀ g, F (u * g) = F g) →
    (∀ x, ∫ g, F (g * x) ∂νS 𝕜 n = ∫ g, F g ∂νS 𝕜 n) ∧ ∫ g, F (SymplecticTransfer.Jn n 𝕜 * tr g) ∂νS 𝕜 n = ∫ g, F g ∂νS 𝕜 n
def WhB : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), (∀ β N (g : G 𝕜 n), gg β N (SymplecticTransfer.Jn n 𝕜 * tr g) = gg β N g) ∧
  (∀ β N, 0 ≤ β → ∀ S : Set (G 𝕜 n), IsCompact S → ∃ C : ℝ, ∀ x ∈ S, ∀ g, gg β N (g * x) ≤ C * gg β N g) ∧
  (∀ β N, Continuous (gg β N : G 𝕜 n → ℝ) ∧ ∀ u, SymplecticTransfer.UniT u → ∀ g : G 𝕜 n, gg β N (u * g) = gg β N g) ∧
  ∀ b α (W : G 𝕜 n → ℂ), 0 ≤ α → WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α (contragredientWhittaker W) ∧ ∀ x, WhittakerWithSharpGauge b α (SymplecticTransfer.rt x W)
def GaugeIntegrability₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (β β' σ : ℝ), 0 ≤ β → 0 ≤ β' →
  (β + β' < σ → ∃ N, Integrable (fun h => gg β N (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2))) (νS 𝕜 n) ∧
    Integrable (fun h => gg β N h * gg β' 0 h * ((1 + ‖lr h‖) ^ N)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * σ)) (νS 𝕜 n)) ∧
  (β < σ → ∃ (N : ℕ) (C : ℝ), ∀ t : G 𝕜 n,
    Integrable (fun x : G 𝕜 n => ((1 + ‖fun a b => x.val a b‖) ^ N)⁻¹ * gg β 0 (t * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (n - 1) / 2))) (μG 𝕜 n) ∧
    ∫ x, ((1 + ‖fun a b => x.val a b‖) ^ N)⁻¹ * gg β 0 (t * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (n - 1) / 2)) ∂μG 𝕜 n ≤ C * gg β 0 t)
def GodementStepPreservesGauge : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (b : Bool) (α : ℝ) i (u : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)),
  |u.re| ≤ α → WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge b α (God b (C.ch i u) W Φ)
def GodementTranslationProperty : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (b : Bool) i (u : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)),
  (∀ x, ∃ Φ' : SchwartzMatrixSpace 𝕜 n (n + 1), SymplecticTransfer.rt x (God b (C.ch i u) W Φ) = God b (C.ch i u) W Φ') ∧
  (∀ c, God b (C.ch i (u + c)) (fun h => W h * ab (dt h) c) Φ = fun g => God b (C.ch i u) W Φ g * ab (dt g) c) ∧
  ∀ σ, Sg σ W → Sg (σ * C.ch i 0 (-1)) (God b (C.ch i u) W Φ)
def Dual : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (b : Bool) (α : ℝ) i (u : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)),
  |u.re| ≤ α → WhittakerWithSharpGauge b α W → contragredientWhittaker (God b (C.ch i u) W Φ) =
    fun g => C.ch i 0 ((-1) ^ n) * God (!b) (fun x => (C.ch i u x)⁻¹) (contragredientWhittaker W) (fun ξ => matrixFourierTransform b Φ (-ξ)) g
def StA : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (α α' : ℝ) i (u s c₁ c₂ σ : ℂ) (W w : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)),
  |u.re| ≤ α → 0 ≤ α' → α + α' < s.re → s.re < 1 - α - α' → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w → Sg σ w →
  EqualRankFunctionalEquation₂ s c₁ W w → GodementJacquetEquation (C.ch i (u + s)) c₂ w → AdjacentRankFunctionalEquation s ((if n = 0 then 1 else σ) * c₁ * c₂) (God true (C.ch i u) W Φ) w
def EqualRankFromAdjacentRank : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (α α' : ℝ) i (u s c₁ c₂ : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ)
  (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)), |u.re| ≤ α' → 0 ≤ α → α + α' < s.re → s.re < 1 - α - α' → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
  AdjacentRankFunctionalEquation s c₁ W w → GodementJacquetEquation (C.ch i (u + s)) c₂ W → EqualRankFunctionalEquation₂ s (C.ch i 0 (-1) ^ n * c₁ * c₂) W (God false (C.ch i u) w Φ)
def GindikinKarpelevichOpenCone₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Fin n → ℝ), StrictAnti ν →
  Integrable fun Y : NP n → 𝕜 => ph ν (SymplecticTransfer.Jn n 𝕜 * uN Y)
def GodementJacquetStripSections : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (i : Fin n → C.I) (μ : Fin n → ℂ) j (s : ℂ) f,
  (∀ a, 0 < (μ a + s).re ∧ (μ a + s).re < 1) → IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f →
  GodementJacquetEquation (C.ch j s) (∏ a, C.gam (i a + j) (μ a + s)) f
def GodementJacquetForJacquetIntegrals : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) (b : Bool) (i : Fin n → C.I) (μ : Fin n → ℂ) j (s : ℂ) f,
  (∀ a, 0 < (μ a + s).re ∧ (μ a + s).re < 1) → StrictMono (fun a => (μ a).re) → IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f →
  GodementJacquetEquation (C.ch j s) (∏ a, C.gam (i a + j) (μ a + s)) (LowerBorelJacquetIntegral b f)
def GodementEqJacquetIntegral : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (b : Bool) Φ i μ (n : ℕ), Sh μ n →
  IsLowerBorelSection (fun a : Fin n => C.ch (i a) (μ a)) (IteratedGodementSection C Φ i μ n) ∧ GodementTower C b Φ i μ n = LowerBorelJacquetIntegral b (IteratedGodementSection C Φ i μ n)
def ApI : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) i μ (n : ℕ), Sh μ n → ∃ B : ℝ, ∀ U ∈ 𝓝 (1 : G 𝕜 n), ∃ Φ,
  ∫ k : MaximalCompactGL 𝕜 n, ‖IteratedGodementSection C Φ i μ n k‖ ∂hm _ ≤ B ∧ ∀ f (δ : ℝ), IsLowerBorelSection (fun a : Fin n => C.ch (i a) (μ a)) f →
    (∀ u ∈ U, ∀ k : MaximalCompactGL 𝕜 n, ‖f (u⁻¹ * k) - f k‖ ≤ δ) → ∀ k : MaximalCompactGL 𝕜 n,
      ‖∫ k₀ : MaximalCompactGL 𝕜 n, f k₀ * IteratedGodementSection C Φ i μ n (k * k₀.1⁻¹) ∂hm _ - f k‖ ≤ B * δ
def ArchimedeanLocalFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (C : CF 𝕜) (n : ℕ) Φ i μ Φ' i' μ' (s : ℂ), Sh μ (n + 1) → Sh μ' n →
  (∀ a < n + 1, ∀ b < n, 0 < (s + μ a + μ' b).re ∧ (s + μ a + μ' b).re < 1) →
  AdjacentRankFunctionalEquation s ((∏ b ∈ Finset.range n, C.ch (i' b) 0 (-1)) ^ n *
                                  ∏ a ∈ Finset.range (n + 1), ∏ b ∈ Finset.range n, C.gam (i a + i' b) (s + μ a + μ' b))
    (GodementTower C true Φ i μ (n + 1)) (GodementTower C false Φ' i' μ' n)
def ExistsCharacterFamilies : Prop := (∃ C : CF ℝ, ∃ e : ℕ ≃+ C.I, (∀ i u x, C.ch (e i) u x = chR i u x) ∧ ∀ i s, C.gam (e i) s = BaseChangeAndInduction.gR i 0 s) ∧
  ∃ C : CF ℂ, ∃ e : ℤ ≃+ C.I, (∀ i u x, C.ch (e i) u x = chC i u x) ∧ ∀ i s, C.gam (e i) s = BaseChangeAndInduction.gC i 0 s
def JacquetIntegralImplication : Prop := IwasawaMeasureFormula → GindikinKarpelevichOpenCone₂ → GodementJacquetStripSections → GodementJacquetForJacquetIntegrals
def LocalFunctionalEquationImplication : Prop := GodementStepPreservesGauge → GodementTranslationProperty → StA → EqualRankFromAdjacentRank → GodementJacquetForJacquetIntegrals → GodementEqJacquetIntegral → ArchimedeanLocalFunctionalEquation
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
open Matrix MeasureTheory Filter Topology Set Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections Real
variable {n : ℕ}
theorem one_var {d σ B : ℝ} {M : ℕ} (hd : 0 < d) (hB : 0 ≤ B) (hσ : B < σ) (hM : 2 * d * σ ≤ M) (s : ℝ) :
    exp (d * σ * s) * max (exp s) (exp s)⁻¹ ^ (d * B) * ((1 + exp s) ^ M)⁻¹ ≤ exp (-(d * (σ - B)) * |s|) := by
  rcases le_total 0 s with h | h
  · have hm : max (exp s) (exp s)⁻¹ = exp s :=
      max_eq_left (by rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith))
    rw [hm, abs_of_nonneg h, ← Real.exp_mul]
    have h1 : exp (2 * d * σ * s) ≤ (1 + exp s) ^ M := calc
      exp (2 * d * σ * s) ≤ exp (M * s) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM h)
      _ = exp s ^ M := by rw [Real.exp_nat_mul]
      _ ≤ (1 + exp s) ^ M := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
    have h2 : ((1 + exp s) ^ M)⁻¹ ≤ exp (-(2 * d * σ * s)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h1
    calc _ ≤ exp (d * σ * s) * exp (s * (d * B)) * exp (-(2 * d * σ * s)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · have hm : max (exp s) (exp s)⁻¹ = exp (-s) := by
      rw [← Real.exp_neg]; exact max_eq_right (Real.exp_le_exp.2 (by linarith))
    rw [hm, abs_of_nonpos h, ← Real.exp_mul]
    have h2 : ((1 + exp s) ^ M)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.exp_pos s]))
    calc _ ≤ exp (d * σ * s) * exp (-s * (d * B)) * 1 := by gcongr
      _ = _ := by rw [mul_one, ← Real.exp_add]; congr 1; ring
theorem int_f {δ : ℝ} (hδ : 0 < δ) : Integrable fun s : ℝ => exp (-δ * |s|) := by
  have h1 : IntegrableOn (fun s : ℝ => exp (-δ * |s|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hδ).congr_fun (fun s hs => by simp [abs_of_pos (Set.mem_Ioi.1 hs)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun s : ℝ => exp (-δ * |s|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun (fun s hs => by
      simp [abs_of_nonpos (Set.mem_Iic.1 hs)]) measurableSet_Iic
  have := h2.union h1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
theorem prod_inj_le {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ → ℝ) (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1)
    (e : ι → κ) (he : Function.Injective e) : ∏ p, f p ≤ ∏ i, f (e i) := by
  classical
  rw [← Finset.prod_image (s := Finset.univ) (g := e) (f := f) (fun a _ b _ h => he h),
    ← Finset.prod_mul_prod_compl (Finset.univ.image e)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h0 _) (Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _)
theorem prod_indexPairs_eq_prod_pow (g : Fin n → ℝ) : ∏ p : NP n, g p.1.2 = ∏ a, g a ^ (a : ℕ) := by
  classical
  have e : ∏ p : NP n, g p.1.2 = ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), g q.2 :=
    (Finset.prod_subtype ((Finset.univ).filter fun q : Fin n × Fin n => q.1 < q.2) (fun x => by simp) (fun q => g q.2)).symm
  rw [e, Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_filter]
  change ∏ x ∈ Finset.univ.filter (fun x : Fin n => x < a), g a = _
  rw [Finset.prod_const]
  congr 1
  rw [show (Finset.univ.filter fun x : Fin n => x < a) = Finset.Iio a by ext; simp, Fin.card_Iio]
theorem root_le (M : ℕ) (t : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) (h : ∀ l : Fin n, l.val + 1 = n → exp (t l) ≤ n * L) :
    (∏ p : NP n, ((1 + exp (t p.1.1) / exp (t p.1.2)) ^ (n * M))⁻¹) * ((1 + L) ^ (n * M))⁻¹ ≤
      (n : ℝ) ^ (n * M) * ∏ a, ((1 + exp (t a)) ^ M)⁻¹ := by
  rcases n with _ | m
  · simp
  set l := Fin.last m
  set E := exp (t l)
  have E0 : 0 < E := Real.exp_pos _
  have hE : E ≤ (m + 1 : ℕ) * L := h l (by simp [l])
  set D : ℝ := ((m + 1 : ℕ) : ℝ)
  have D1 : 1 ≤ D := by simp [D]
  set P := 1 + L
  have P1 : 1 ≤ P := by simp [P, hL]
  have hEP : 1 + E ≤ D * P := by simp only [P]; nlinarith
  set r : Fin m → ℝ := fun a => 1 + exp (t a.castSucc) / E
  have r1 : ∀ a, 1 ≤ r a := fun a => by simp only [r]; have := div_pos (Real.exp_pos (t a.castSucc)) E0; linarith
  have h1 : ∀ a, 1 + exp (t a.castSucc) ≤ r a * (D * P) := fun a => by
    have q : exp (t a.castSucc) = exp (t a.castSucc) / E * E := by field_simp
    have w := div_pos (Real.exp_pos (t a.castSucc)) E0
    calc 1 + exp (t a.castSucc) ≤ r a * (1 + E) := by simp only [r]; nlinarith
      _ ≤ _ := by gcongr
  have hR : (∏ p : NP (m + 1), ((1 + exp (t p.1.1) / exp (t p.1.2)) ^ ((m + 1) * M))⁻¹) ≤ ∏ a, (r a ^ M)⁻¹ := by
    refine (prod_inj_le (fun p : NP (m + 1) => ((1 + exp (t p.1.1) / exp (t p.1.2)) ^ ((m + 1) * M))⁻¹)
      (fun p => by positivity) (fun p => inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
      (fun a : Fin m => (⟨(a.castSucc, Fin.last m), Fin.castSucc_lt_last a⟩ : NP (m + 1))) ?_).trans ?_
    · have := div_pos (Real.exp_pos (t p.1.1)) (Real.exp_pos (t p.1.2)); linarith
    · intro a b e
      simpa using congrArg (fun p : NP (m + 1) => p.1.1) e
    · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_
      refine inv_anti₀ (by have := r1 a; positivity) (pow_le_pow_right₀ (r1 a) ?_)
      nlinarith [Nat.zero_le (m * M)]
  have hA : ∏ a, (1 + exp (t a)) ^ M ≤ (∏ a, r a ^ M) * (D * P) ^ ((m + 1) * M) := by
    rw [Fin.prod_univ_castSucc]
    have : (D * P) ^ ((m + 1) * M) = (∏ a : Fin m, (D * P) ^ M) * (D * P) ^ M := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]; congr 1; ring
    rw [this, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_) ?_ (by positivity) ?_
    · rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h1 a) _
    · exact pow_le_pow_left₀ (by positivity) hEP _
    · exact Finset.prod_nonneg fun a _ => by have := r1 a; positivity
  have rp : 0 < ∏ a, r a ^ M := Finset.prod_pos fun a _ => pow_pos (by linarith [r1 a]) _
  have Pp : 0 < P ^ ((m + 1) * M) := by positivity
  have Ap : 0 < ∏ a, (1 + exp (t a)) ^ M := Finset.prod_pos fun a _ => pow_pos (by positivity) _
  rw [Finset.prod_inv_distrib (f := fun a => (1 + exp (t a)) ^ M)]
  calc _ ≤ (∏ a, r a ^ M)⁻¹ * (P ^ ((m + 1) * M))⁻¹ := by
        rw [← Finset.prod_inv_distrib]; gcongr
    _ ≤ D ^ ((m + 1) * M) * (∏ a, (1 + exp (t a)) ^ M)⁻¹ := by
        rw [mul_pow] at hA
        have Dp : 0 < D ^ ((m + 1) * M) := by positivity
        calc (∏ a, r a ^ M)⁻¹ * (P ^ ((m + 1) * M))⁻¹
            = D ^ ((m + 1) * M) * ((∏ a, r a ^ M) * (D ^ ((m + 1) * M) * P ^ ((m + 1) * M)))⁻¹ := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ Ap hA) Dp.le
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open MeasureTheory
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open ArchimedeanWhittakerTheory.GodementSections
def tI {n : ℕ} (β ν : ℝ) (M : ℕ) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (β * |t i| - ν * t i) *
    (((1 + Real.exp (s i.castSucc - t i)) ^ M)⁻¹ * ((1 + Real.exp (t i - s i.succ)) ^ M)⁻¹)
def TorusIntegralBound₂ : Prop := ∀ (n : ℕ) (β ν ε : ℝ) (N : ℕ), |ν| ≤ β → 0 < ε → ∃ (M : ℕ) (C : ℝ), ∀ s : Fin (n + 1) → ℝ,
  Integrable (tI β ν M s) ∧ ∫ t, tI β ν M s t ≤ C * ((∏ j, Real.exp ((β + ε) * |s j| - ν * s j)) *
    ∏ p : NP (n + 1), ((1 + Real.exp (s p.1.1 - s p.1.2)) ^ N)⁻¹)
def UniformFourierSliceDecay : Prop := ∀ (V L : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure]
  (Φ : SchwartzMap V ℂ) (R : ℝ) (N : ℕ), ∃ C : ℝ, ∀ (B : L →L[ℝ] V) (x : V) (r : ℝ) (ℓ : L →L[ℝ] ℝ), 0 ≤ r → ‖B‖ ≤ R →
    (∀ y, r + ‖y‖ ≤ R * ‖x + B y‖) →
    ‖∫ y, Φ (x + B y) * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ‖ ≤ C * (((1 + r) ^ N)⁻¹ * ((1 + ‖ℓ‖) ^ N)⁻¹)
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [MeasurableSpace L]
  [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure]

lemma fd_key (f : L → ℂ) (n : ℕ) (hf : ContDiff ℝ n f) (T : ℝ)
    (hI : ∀ m ≤ n, Integrable (fun v => ‖iteratedFDeriv ℝ m f v‖) μ)
    (hT : ∀ m ≤ n, ∫ v, ‖iteratedFDeriv ℝ m f v‖ ∂μ ≤ T) (ℓ : L →L[ℝ] ℝ) (v : L) :
    |ℓ v| ^ n * ‖∫ y, f y * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ‖ ≤
      ‖v‖ ^ n * (2 ^ n * ((n + 1) * T)) := by
  have : ProperSpace L := FiniteDimensional.proper_real L
  set Lb : L →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).comp ℓ with hLb
  have hF : VectorFourier.fourierIntegral Real.fourierChar μ Lb.toLinearMap₁₂ f (-1) =
      ∫ y, f y * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ := by
    unfold VectorFourier.fourierIntegral
    congr 1
    funext y
    simp [hLb, Circle.smul_def, Real.fourierChar_apply, mul_comm]
    left
    congr 1
    ring
  have h := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (μ := μ) Lb (f := f) (K := 0)
    (N := n) hf (fun k m hk hm => by
      have hk0 : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hk
      subst hk0
      simpa using hI m (by exact_mod_cast hm)) (k := 0) (n := n) le_rfl le_rfl v (-1)
  rw [norm_iteratedFDeriv_zero, hF] at h
  have hS : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ∂μ ≤ (n + 1) * T := by
    have := Finset.sum_le_card_nsmul (Finset.range (0 + 1) ×ˢ Finset.range (n + 1))
      (fun p => ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ∂μ) T (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have h0 : p.1 = 0 := by omega
        simp only [h0, pow_zero, one_mul]
        exact hT _ (by omega))
    simpa using this
  have e1 : |Lb v (-1)| = |ℓ v| := by simp [hLb]
  rw [e1] at h
  have e2 : ‖v‖ ^ n * (2 * Real.pi * ‖Lb‖) ^ 0 * (2 * ((0 : ℕ) : ℝ) + 2) ^ n = ‖v‖ ^ n * 2 ^ n := by simp
  rw [e2] at h
  calc _ ≤ _ := h
    _ ≤ ‖v‖ ^ n * 2 ^ n * ((n + 1) * T) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

lemma fd (f : L → ℂ) (n : ℕ) (hf : ContDiff ℝ n f) (T : ℝ) (hT0 : 0 ≤ T)
    (hI : ∀ m ≤ n, Integrable (fun v => ‖iteratedFDeriv ℝ m f v‖) μ)
    (hT : ∀ m ≤ n, ∫ v, ‖iteratedFDeriv ℝ m f v‖ ∂μ ≤ T) (ℓ : L →L[ℝ] ℝ) :
    ‖ℓ‖ ^ n * ‖∫ y, f y * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ‖ ≤
      2 ^ n * ((n + 1) * T) := by
  have key := fd_key μ f n hf T hI hT ℓ
  set F := ‖∫ y, f y * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ‖
  set T' : ℝ := 2 ^ n * ((n + 1) * T)
  have hT' : 0 ≤ T' := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using key 0
  have hF0 : 0 ≤ F := norm_nonneg _
  rcases hF0.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hT'
  set Q := T' / F
  have hQ : 0 ≤ Q := by positivity
  set b := Q ^ ((n : ℝ)⁻¹)
  have hb : 0 ≤ b := Real.rpow_nonneg hQ _
  have hbn : b ^ n = Q := Real.rpow_inv_natCast_pow hQ hn.ne'
  have hl : ‖ℓ‖ ≤ b := by
    refine ℓ.opNorm_le_bound hb fun v => ?_
    rw [Real.norm_eq_abs]
    have h1 : |ℓ v| ^ n ≤ (b * ‖v‖) ^ n := by
      rw [mul_pow, hbn]
      have := key v
      rw [← le_div_iff₀ h0] at this
      calc _ ≤ ‖v‖ ^ n * T' / F := this
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hn.ne').mp h1
  calc ‖ℓ‖ ^ n * F ≤ b ^ n * F := by gcongr
    _ = T' := by rw [hbn]; exact div_mul_cancel₀ _ h0.ne'
end

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have h2 : 0 ≤ t ^ N := by positivity
    have h3 : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  · have h1 : (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at h1
    have h3 : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith

section
variable {V L : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma D_g (Φ : SchwartzMap V ℂ) (B : L →L[ℝ] V) (x : V) (m : ℕ) (y : L) :
    ‖iteratedFDeriv ℝ m (fun y => Φ (x + B y)) y‖ ≤ ‖iteratedFDeriv ℝ m Φ (x + B y)‖ * ‖B‖ ^ m := by
  have hc : ContDiff ℝ ∞ (fun z => Φ (x + z)) := Φ.smooth'.comp (by fun_prop)
  have e : (fun y => Φ (x + B y)) = (fun z => Φ (x + z)) ∘ B := rfl
  rw [e, B.iteratedFDeriv_comp_right hc y (mod_cast le_top), iteratedFDeriv_comp_add_left']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

lemma g_smooth (Φ : SchwartzMap V ℂ) (B : L →L[ℝ] V) (x : V) :
    ContDiff ℝ ∞ (fun y => Φ (x + B y)) := Φ.smooth'.comp (by fun_prop)

lemma schwartz_iteratedFDeriv_decay (Φ : SchwartzMap V ℂ) (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, (1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ m Φ w‖ ≤ C := by
  refine ⟨2 ^ k * (Finset.Iic (k, m)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) Φ, by positivity, fun w => ?_⟩
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, m)) le_rfl le_rfl Φ w
end

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus

lemma one_add_pow_inv_integrable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure] :
    Integrable (fun y : L => ((1 + ‖y‖) ^ (Module.finrank ℝ L + 1))⁻¹) μ := by
  have h := integrable_one_add_norm (E := L) (μ := μ) (r := ((Module.finrank ℝ L + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  have : (0 : ℝ) ≤ 1 + ‖y‖ := by positivity
  simp only []
  rw [Real.rpow_neg this, Real.rpow_natCast]

lemma slice_bd {V L : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]
    (Φ : SchwartzMap V ℂ) (N D m : ℕ) (C R r : ℝ) (hR : 1 ≤ R) (hr : 0 ≤ r)
    (hC : ∀ w, (1 + ‖w‖) ^ (N + D) * ‖iteratedFDeriv ℝ m Φ w‖ ≤ C)
    (B : L →L[ℝ] V) (x : V) (hB : ‖B‖ ≤ R) (y : L) (hy : r + ‖y‖ ≤ R * ‖x + B y‖) :
    ‖iteratedFDeriv ℝ m (fun y => Φ (x + B y)) y‖ ≤
      C * R ^ m * R ^ (N + D) * ((1 + r) ^ N)⁻¹ * ((1 + ‖y‖) ^ D)⁻¹ := by
  set w := x + B y
  set X := ‖iteratedFDeriv ℝ m Φ w‖
  have hX : 0 ≤ X := norm_nonneg _
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  set c := R * (1 + ‖w‖)
  have h1 : 1 + r ≤ c := by simp only [c]; nlinarith
  have h2 : 1 + ‖y‖ ≤ c := by simp only [c]; nlinarith
  have h3 : (1 + r) ^ N * (1 + ‖y‖) ^ D ≤ c ^ (N + D) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) h1 N) (pow_le_pow_left₀ (by linarith) h2 D)
      (by positivity) (pow_nonneg (by linarith) N)
  have h4 : X * ((1 + r) ^ N * (1 + ‖y‖) ^ D) ≤ C * R ^ (N + D) := by
    calc _ ≤ X * c ^ (N + D) := by gcongr
      _ = ((1 + ‖w‖) ^ (N + D) * X) * R ^ (N + D) := by simp only [c]; rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hC w
  have h5 : X ≤ C * R ^ (N + D) * ((1 + r) ^ N)⁻¹ * ((1 + ‖y‖) ^ D)⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h4
  have hR0 : 0 ≤ R := by linarith
  have hC0 : 0 ≤ C := by
    have := hC 0
    exact le_trans (by positivity) this
  calc _ ≤ X * ‖B‖ ^ m := D_g Φ B x m y
    _ ≤ X * R ^ m := by gcongr
    _ ≤ (C * R ^ (N + D) * ((1 + r) ^ N)⁻¹ * ((1 + ‖y‖) ^ D)⁻¹) * R ^ m := by gcongr
    _ = _ := by ring

theorem ud : ArchimedeanWhittakerTheory.GaugeTorusIntegral.UniformFourierSliceDecay := by
  intro V L _ _ _ _ _ _ _ μ _ Φ R N
  set R' := max R 1
  have hR' : 1 ≤ R' := le_max_right _ _
  set D := Module.finrank ℝ L + 1
  have hdec := fun m => schwartz_iteratedFDeriv_decay Φ (N + D) m
  choose Cc hCc0 hCc using hdec
  have hh := one_add_pow_inv_integrable (L := L) μ
  set H := ∫ y : L, ((1 + ‖y‖) ^ D)⁻¹ ∂μ
  have hH : 0 ≤ H := integral_nonneg fun y => by positivity
  set bm : ℕ → ℝ := fun m => Cc m * R' ^ m * R' ^ (N + D) * H
  have hbm : ∀ m, 0 ≤ bm m := fun m => by have := hCc0 m; positivity
  set T0 := ∑ m ∈ Finset.range (N + 1), bm m
  have hT0 : 0 ≤ T0 := Finset.sum_nonneg fun m _ => hbm m
  refine ⟨2 ^ N * (T0 + 2 ^ N * ((N + 1) * T0)), fun B x r ℓ hr hB hy => ?_⟩
  set a := ((1 + r) ^ N)⁻¹
  have ha : 0 < a := by positivity
  set g : L → ℂ := fun y => Φ (x + B y)
  have hg : ContDiff ℝ ∞ g := g_smooth Φ B x
  have hp : ∀ m y, ‖iteratedFDeriv ℝ m g y‖ ≤ Cc m * R' ^ m * R' ^ (N + D) * a * ((1 + ‖y‖) ^ D)⁻¹ := fun m y =>
    slice_bd Φ N D m (Cc m) R' r hR' hr (hCc m) B x (hB.trans (le_max_left _ _)) y
      ((hy y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hI : ∀ m, Integrable (fun v => ‖iteratedFDeriv ℝ m g v‖) μ := fun m => by
    refine (hh.const_mul (Cc m * R' ^ m * R' ^ (N + D) * a)).mono' ?_
      (Filter.Eventually.of_forall fun y => by rw [norm_norm]; exact hp m y)
    exact ((hg.continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
  have hT : ∀ m ≤ N, ∫ v, ‖iteratedFDeriv ℝ m g v‖ ∂μ ≤ T0 * a := fun m hm => by
    calc _ ≤ ∫ y, Cc m * R' ^ m * R' ^ (N + D) * a * ((1 + ‖y‖) ^ D)⁻¹ ∂μ :=
          integral_mono (hI m) (hh.const_mul _) (hp m)
      _ = bm m * a := by rw [integral_const_mul]; simp only [bm, H]; ring
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := bm) (fun m _ => hbm m) (Finset.mem_range.mpr (by omega))
  have hTa : 0 ≤ T0 * a := by positivity
  have f0 := fd μ g 0 (hg.of_le (mod_cast le_top)) (T0 * a) hTa (fun m _ => hI m)
    (fun m hm => hT m (by omega)) ℓ
  have f1 := fd μ g N (hg.of_le (mod_cast le_top)) (T0 * a) hTa (fun m _ => hI m)
    (fun m hm => hT m hm) ℓ
  set F := ‖∫ y, g y * Complex.exp (2 * Real.pi * Complex.I * (ℓ y : ℝ)) ∂μ‖
  have hF : 0 ≤ F := norm_nonneg _
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at f0
  have hb := one_add_pow_le ‖ℓ‖ (norm_nonneg _) N
  have hl : (0 : ℝ) < (1 + ‖ℓ‖) ^ N := by positivity
  rw [show (2 ^ N * (T0 + 2 ^ N * ((N + 1) * T0)) * (a * ((1 + ‖ℓ‖) ^ N)⁻¹) : ℝ) =
    (2 ^ N * (T0 * a + 2 ^ N * ((N + 1) * (T0 * a)))) / (1 + ‖ℓ‖) ^ N by
      rw [div_eq_mul_inv]; ring, le_div_iff₀ hl]
  calc F * (1 + ‖ℓ‖) ^ N ≤ F * (2 ^ N * (1 + ‖ℓ‖ ^ N)) := by gcongr
    _ = 2 ^ N * (F + ‖ℓ‖ ^ N * F) := by ring
    _ ≤ _ := by gcongr

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open MeasureTheory
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr
def K {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (b : Bool) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (t : G 𝕜 n) (g : G 𝕜 (n + 1)) : ℂ :=
  ∫ Y : NP (n + 1) → 𝕜, Φ (hy t⁻¹ 0 (uN Y * g)) * ps (!b) (SymplecticTransfer.supA (uN Y).val)
def GodementUnipotentEquivariance : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (b : Bool) (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ)
  (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ), IsUnipotentEquivariant b W → IsUnipotentEquivariant b (God b χ W Φ)
def KBd : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (M : ℕ), ∃ C : ℝ,
  ∀ (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ), ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ k' ∈ MaximalCompactGL 𝕜 (n + 1), ‖K b Φ (dg t * k) (dg s * k')‖ ≤
    C * (Real.exp (dk 𝕜 * (∑ i : Fin n, ((n : ℝ) - i) * t i - ∑ j : Fin (n + 1), (j : ℝ) * s j)) *
      ∏ i : Fin n, ((1 + Real.exp (s i.castSucc - t i)) ^ M)⁻¹ * ((1 + Real.exp (t i - s i.succ)) ^ M)⁻¹)
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace FourierTransform
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr

theorem four_ex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ y, (∀ x, B x y = 0) → y = 0) :
    ∃ T : SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ, ∀ Φ y,
      T Φ y = ∫ x, Φ x * Complex.exp (2 * Real.pi * Complex.I * (B x y : ℂ)) ∂μ := by
  let e := toEuclidean (E := V)
  let A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (InnerProductSpace.toDual ℝ _).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LinearMap.lcomp ℝ ℝ e.symm.toLinearEquiv.toLinearMap) ∘ₗ (-B.flip)
  have hA : ∀ y u, ⟪u, A y⟫_ℝ = -B (e.symm u) y := fun y u => by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  have inj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun y h => hB y fun x => by
    have := hA y (e x); rw [h] at this; simpa using this.symm
  let A' := (A.linearEquivOfInjective inj (by simp)).toContinuousLinearEquiv
  have := e.isAddHaarMeasure_map μ
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map e) volume
  refine ⟨(Measure.addHaarScalarFactor (μ.map e) volume : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A' ∘L
    SchwartzMap.fourierTransformCLM ℂ ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm, fun Φ y => ?_⟩
  have k := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
    fun u => Φ (e.symm u) * Complex.exp (2 * Real.pi * Complex.I * (B (e.symm u) y : ℂ))
  erw [h, integral_smul_nnreal_measure] at k
  refine Eq.trans ?_ (k.trans (by simp))
  rw [NNReal.smul_def, Complex.real_smul]
  refine congrArg (HMul.hMul _) ((Real.fourier_eq (fun u => Φ (e.symm u)) (A y)).trans (integral_congr_ae (.of_forall fun u => ?_)))
  simp only [hA, neg_neg, Circle.smul_def, smul_eq_mul, mul_comm (Φ _), Real.fourierChar_apply]
  congr 1; push_cast; ring_nf

variable {𝕜 : Type} [RCLike 𝕜]
def sg (b : Bool) : ℝ := if b then 1 else -1
theorem ps_eq (b : Bool) (z : 𝕜) : ps b z = Complex.exp (2 * Real.pi * Complex.I * ((sg b * dk 𝕜 * RCLike.re z : ℝ) : ℂ)) := by
  unfold ps sg; congr 1; split_ifs <;> push_cast <;> ring
theorem realDegree_pos₁₀ : 0 < dk 𝕜 := Module.finrank_pos
def VectorFourierPairing (b : Bool) (ι : Type) [Fintype ι] : (ι → 𝕜) →ₗ[ℝ] (ι → 𝕜) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => sg b * dk 𝕜 * RCLike.re (x ⬝ᵥ y))
    (fun x x' y => by simp [add_dotProduct]; ring) (fun c x y => by simp [smul_dotProduct, RCLike.smul_re]; ring)
    (fun x y y' => by simp [dotProduct_add]; ring) (fun c x y => by simp [dotProduct_smul, RCLike.smul_re]; ring)
theorem sign_ne_zero₂ (b : Bool) : sg b ≠ 0 := by unfold sg; split_ifs <;> norm_num
theorem re_self (z : 𝕜) : RCLike.re (conj z * z) = ‖z‖ ^ 2 := by
  rw [RCLike.conj_mul]; norm_cast
theorem eq_zero_of_forall_Bv_eq_zero (b : Bool) {ι : Type} [Fintype ι] (y : ι → 𝕜) (h : ∀ x, VectorFourierPairing b ι x y = 0) : y = 0 := funext fun i => by
  have := h (Pi.single i (conj (y i)))
  simp only [VectorFourierPairing, LinearMap.mk₂_apply, single_dotProduct, re_self] at this
  have h2 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast realDegree_pos₁₀
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (sign_ne_zero₂ b) h2.ne')
  simpa using this
theorem exists_schwartz_fourierTransform (b : Bool) (ι : Type) [Fintype ι] :
    ∃ T : SchwartzMap (ι → 𝕜) ℂ →L[ℂ] SchwartzMap (ι → 𝕜) ℂ, ∀ Φ, ⇑(T Φ) = ft b Φ := by
  obtain ⟨T, hT⟩ := four_ex (volume : Measure (ι → 𝕜)) (VectorFourierPairing b ι) (fun y h => eq_zero_of_forall_Bv_eq_zero b y h)
  refine ⟨((dk 𝕜 : ℂ) ^ Fintype.card ι) • T, fun Φ => funext fun y => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, hT, ft, smul_eq_mul, ps_eq]; rfl
def ftS (b : Bool) {ι : Type} [Fintype ι] : SchwartzMap (ι → 𝕜) ℂ →L[ℂ] SchwartzMap (ι → 𝕜) ℂ := (exists_schwartz_fourierTransform b ι).choose
@[simp] theorem coe_schwartzFourierTransform (b : Bool) {ι : Type} [Fintype ι] (Φ : SchwartzMap (ι → 𝕜) ℂ) : ⇑(ftS b Φ) = ft b Φ :=
  (exists_schwartz_fourierTransform b ι).choose_spec Φ
def MatrixFourierPairing (b : Bool) (n m : ℕ) : (Fin n → Fin m → 𝕜) →ₗ[ℝ] (Fin n → Fin m → 𝕜) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => sg b * dk 𝕜 * RCLike.re (∑ i, x i ⬝ᵥ y i))
    (fun x x' y => by simp [add_dotProduct, Finset.sum_add_distrib]; ring)
    (fun c x y => by simp [smul_dotProduct, ← Finset.smul_sum, RCLike.smul_re]; ring)
    (fun x y y' => by simp [dotProduct_add, Finset.sum_add_distrib]; ring)
    (fun c x y => by simp [dotProduct_smul, ← Finset.smul_sum, RCLike.smul_re]; ring)
theorem eq_zero_of_forall_BM_eq_zero (b : Bool) {n m : ℕ} (y : Fin n → Fin m → 𝕜) (h : ∀ x, MatrixFourierPairing b n m x y = 0) : y = 0 := funext fun i => funext fun j => by
  have := h (Pi.single i (Pi.single j (conj (y i j))))
  have e : ∑ k, (Pi.single i (Pi.single j (conj (y i j))) : Fin n → Fin m → 𝕜) k ⬝ᵥ y k = conj (y i j) * y i j := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]; simp
  simp only [MatrixFourierPairing, LinearMap.mk₂_apply, e, re_self] at this
  have h2 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast realDegree_pos₁₀
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (sign_ne_zero₂ b) h2.ne')
  simpa using this
theorem matrixFourierSchwartz_ex (b : Bool) (n m : ℕ) :
    ∃ T : SchwartzMatrixSpace 𝕜 n m →L[ℂ] SchwartzMatrixSpace 𝕜 n m, ∀ Φ, ⇑(T Φ) = matrixFourierTransform b Φ := by
  haveI : (volume : Measure (Fin m → 𝕜)).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (Fin n → Fin m → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨T, hT⟩ := four_ex (volume : Measure (Fin n → Fin m → 𝕜)) (MatrixFourierPairing b n m) (fun y h => eq_zero_of_forall_BM_eq_zero b y h)
  refine ⟨((dk 𝕜 : ℂ) ^ (n * m)) • T, fun Φ => funext fun y => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, hT, matrixFourierTransform, smul_eq_mul, ps_eq]; rfl
def matrixFourierSchwartz (b : Bool) {n m : ℕ} : SchwartzMatrixSpace 𝕜 n m →L[ℂ] SchwartzMatrixSpace 𝕜 n m := (matrixFourierSchwartz_ex b n m).choose
@[simp] theorem matrixFourierSchwartz_coe (b : Bool) {n m : ℕ} (Φ : SchwartzMatrixSpace 𝕜 n m) : ⇑(matrixFourierSchwartz b Φ) = matrixFourierTransform b Φ := (matrixFourierSchwartz_ex b n m).choose_spec Φ

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem ps_norm (b : Bool) (x : 𝕜) : ‖ps b x‖ = 1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * ((sg b * dk 𝕜 * RCLike.re x : ℝ) : ℂ)) =
      ((2 * Real.pi * (sg b * dk 𝕜 * RCLike.re x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ps_eq, this]; exact Complex.norm_exp_ofReal_mul_I _
theorem ps_cont (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by
  unfold ps; have := RCLike.continuous_re (K := 𝕜); fun_prop
theorem ps_add (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  simp only [ps_eq, ← Complex.exp_add]; congr 1; simp only [map_add]; push_cast; ring
theorem ps_neg (b : Bool) (x : 𝕜) : ps b (-x) = ps (!b) x := by
  simp only [ps_eq, map_neg]; congr 2; cases b <;> simp [sg]
theorem ps_zero (b : Bool) : ps b (0 : 𝕜) = 1 := by simp [ps_eq]

variable (p : ι → Prop)
def jn (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : ι → 𝕜 := fun i => if h : p i then y ⟨i, h⟩ else z ⟨i, h⟩
@[simp] theorem jn_apply_left (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) (i : {i // p i}) : jn p y z i = y i := by
  simp [jn, i.2]
@[simp] theorem jn_apply_right (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) (i : {i // ¬p i}) : jn p y z i = z i := by
  simp [jn, i.2]
theorem subtypeJoin_dotProduct (y y' : {i // p i} → 𝕜) (z z' : {i // ¬p i} → 𝕜) :
    jn p y z ⬝ᵥ jn p y' z' = y ⬝ᵥ y' + z ⬝ᵥ z' := by
  simp only [dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  simp
theorem norm_l (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : ‖y‖ ≤ ‖jn p y z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    have := norm_le_pi_norm (jn p y z) i.1; rwa [jn_apply_left] at this
theorem norm_r (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : ‖z‖ ≤ ‖jn p y z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    have := norm_le_pi_norm (jn p y z) i.1; rwa [jn_apply_right] at this
theorem continuous_subtypeJoin : Continuous fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) => jn p q.1 q.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : p i
  · simp only [jn, h, dite_true]; exact (continuous_apply _).comp continuous_fst
  · simp only [jn, h, dite_false]; exact (continuous_apply _).comp continuous_snd
theorem measurePreserving_jn : MeasurePreserving (fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) => jn p q.1 q.2)
    (volume.prod volume) volume :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure 𝕜)) p).symm
theorem measurableEmbedding_jn : MeasurableEmbedding (fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) => jn p q.1 q.2) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => 𝕜) p).symm.measurableEmbedding
def subtypeExtensionLinear : ({i // p i} → 𝕜) →L[ℝ] (ι → 𝕜) :=
  ContinuousLinearMap.pi fun i => if h : p i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {i // p i} => 𝕜) ⟨i, h⟩ else 0
def jR : ({i // ¬p i} → 𝕜) →L[ℝ] (ι → 𝕜) :=
  ContinuousLinearMap.pi fun i => if h : ¬p i then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {i // ¬p i} => 𝕜) ⟨i, h⟩ else 0
theorem jn_eq_jL_add (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : jn p y z = subtypeExtensionLinear p y + jn p 0 z := by
  funext i; by_cases h : p i <;> simp [jn, subtypeExtensionLinear, h]
theorem jn_eq_jR_add (y : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : jn p y z = jR p z + jn p y 0 := by
  funext i; by_cases h : p i <;> simp [jn, jR, h]
def slS (z : {i // ¬p i} → 𝕜) : SchwartzMap (ι → 𝕜) ℂ →L[ℂ] SchwartzMap ({i // p i} → 𝕜) ℂ :=
  SchwartzMap.compCLM ℂ (g := fun y => jn p y z)
    (by
      have : (fun y => jn p y z) = fun y => subtypeExtensionLinear p y + jn p 0 z := funext fun y => jn_eq_jL_add p y z
      rw [this]
      exact (subtypeExtensionLinear (𝕜 := 𝕜) p).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _))
    ⟨1, 1, fun y => by have := norm_l p y z; have := norm_nonneg (jn p y z); simp only [pow_one, one_mul]; linarith⟩
def schwartzSubtypeSlice (y : {i // p i} → 𝕜) : SchwartzMap (ι → 𝕜) ℂ →L[ℂ] SchwartzMap ({i // ¬p i} → 𝕜) ℂ :=
  SchwartzMap.compCLM ℂ (g := fun z => jn p y z)
    (by
      have : (fun z => jn p y z) = fun z => jR p z + jn p y 0 := funext fun z => jn_eq_jR_add p y z
      rw [this]
      exact (jR (𝕜 := 𝕜) p).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _))
    ⟨1, 1, fun z => by have := norm_r p y z; have := norm_nonneg (jn p y z); simp only [pow_one, one_mul]; linarith⟩
@[simp] theorem schwartzSlice_apply (z : {i // ¬p i} → 𝕜) (Φ : SchwartzMap (ι → 𝕜) ℂ) (y) : slS p z Φ y = Φ (jn p y z) := rfl
@[simp] theorem schwartzSubtypeSlice_apply (y : {i // p i} → 𝕜) (Φ : SchwartzMap (ι → 𝕜) ℂ) (z) : schwartzSubtypeSlice p y Φ z = Φ (jn p y z) := rfl

theorem schwartz_dec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : SchwartzMap V ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl Φ x
  rw [norm_iteratedFDeriv_zero] at h
  have p1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

variable {p}
theorem int_ps {V : Type} [MeasurableSpace V] [TopologicalSpace V] [BorelSpace V] [SecondCountableTopology V] {μ : Measure V} {f : V → ℂ} (hf : Integrable f μ) (hc : Continuous f)
    {g : V → ℂ} (hg : Continuous g) (h1 : ∀ x, ‖g x‖ = 1) : Integrable (fun x => f x * g x) μ :=
  hf.norm.mono' (hc.mul hg).aestronglyMeasurable (.of_forall fun x => by simp [h1])

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {p : ι → Prop}

theorem card_split (p : ι → Prop) : Fintype.card {i // p i} + Fintype.card {i // ¬p i} = Fintype.card ι := by
  rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl p)
theorem continuous_const_dotProduct {κ : Type} [Fintype κ] (c : κ → 𝕜) : Continuous fun y : κ → 𝕜 => c ⬝ᵥ y := by
  unfold dotProduct; fun_prop
def hz (p : ι → Prop) (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜) : ℂ :=
  ∫ y, Φ (jn p y z) * ps (!b) (c ⬝ᵥ y)
theorem dot_ct' {κ : Type} [Fintype κ] (c : κ → 𝕜) : Continuous fun y : κ → 𝕜 => y ⬝ᵥ c := by
  unfold dotProduct; fun_prop
theorem schwartz_integrable_addHaar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (Φ : SchwartzMap V ℂ) : Integrable Φ μ := by
  obtain ⟨C, hC, hb⟩ := schwartz_dec Φ (Module.finrank ℝ V + 1)
  exact ((integrable_one_add_norm (μ := μ) (r := ((Module.finrank ℝ V + 1 : ℕ) : ℝ)) (by push_cast; linarith)).const_mul C).mono'
    Φ.continuous.aestronglyMeasurable (.of_forall hb)
theorem int_Φ {κ : Type} [Fintype κ] (Φ : SchwartzMap (κ → 𝕜) ℂ) : Integrable Φ := schwartz_integrable_addHaar _ Φ
theorem integrable_schwartz_join_mul_character (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) :
    Integrable (fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) => Φ (jn p q.1 q.2) * ps (!b) (c ⬝ᵥ q.1)) (volume.prod volume) := by
  have i : Integrable (fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) => Φ (jn p q.1 q.2)) (volume.prod volume) :=
    ((measurePreserving_jn p).integrable_comp_emb (measurableEmbedding_jn p)).2 (int_Φ Φ)
  exact int_ps i (Φ.continuous.comp (continuous_subtypeJoin p)) ((ps_cont _).comp ((continuous_const_dotProduct c).comp continuous_fst)) fun _ => ps_norm _ _
theorem ft_jn_eq_integral_hz (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) (ζ : {i // ¬p i} → 𝕜) :
    ft b Φ (jn p (-c) ζ) = (dk 𝕜 : ℂ) ^ Fintype.card ι * ∫ z, hz p b Φ c z * ps b (z ⬝ᵥ ζ) := by
  rw [ft]; congr 1
  have e : ∀ q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜), Φ (jn p q.1 q.2) * ps b (jn p q.1 q.2 ⬝ᵥ jn p (-c) ζ) =
      Φ (jn p q.1 q.2) * ps (!b) (c ⬝ᵥ q.1) * ps b (q.2 ⬝ᵥ ζ) := fun q => by
    rw [subtypeJoin_dotProduct, ps_add, dotProduct_neg, ps_neg, dotProduct_comm q.1 c, mul_assoc]
  rw [← (measurePreserving_jn p).integral_comp (measurableEmbedding_jn p) (fun x => Φ x * ps b (x ⬝ᵥ jn p (-c) ζ))]
  simp only [e]
  have hI : Integrable (fun q : ({i // p i} → 𝕜) × ({i // ¬p i} → 𝕜) =>
      Φ (jn p q.1 q.2) * ps (!b) (c ⬝ᵥ q.1) * ps b (q.2 ⬝ᵥ ζ)) (volume.prod volume) :=
    int_ps (integrable_schwartz_join_mul_character b Φ c) ((Φ.continuous.comp (continuous_subtypeJoin p)).mul ((ps_cont _).comp ((continuous_const_dotProduct c).comp continuous_fst)))
      ((ps_cont _).comp ((dot_ct' ζ).comp continuous_snd)) fun _ => ps_norm _ _
  rw [integral_prod_symm _ hI]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [hz]
  rw [integral_mul_const]
theorem integrable_partialFourier_schwartz (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) : Integrable (hz p b Φ c) :=
  (integrable_schwartz_join_mul_character b Φ c).integral_prod_right
theorem continuous_hz (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) : Continuous (hz p b Φ c) := by
  obtain ⟨C, hC, hb⟩ := schwartz_dec Φ (Module.finrank ℝ ({i // p i} → 𝕜) + 1)
  refine continuous_of_dominated (bound := fun y => C * (1 + ‖y‖) ^ (-((Module.finrank ℝ ({i // p i} → 𝕜) + 1 : ℕ) : ℝ)))
    (fun z => (((Φ.continuous.comp (continuous_subtypeJoin p)).comp (Continuous.prodMk continuous_id continuous_const)).mul
      ((ps_cont _).comp (continuous_const_dotProduct c))).aestronglyMeasurable) (fun z => .of_forall fun y => ?_)
    ((integrable_one_add_norm (by push_cast; linarith)).const_mul C) (.of_forall fun y => ?_)
  · rw [norm_mul, ps_norm, mul_one]
    refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := norm_l p y z
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 (Nat.cast_nonneg _))
  · exact (Φ.continuous.comp ((continuous_subtypeJoin p).comp (Continuous.prodMk continuous_const continuous_id))).mul continuous_const
theorem integrable_ft_hz (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) : Integrable (ft b (hz p b Φ c)) := by
  have d1 : (dk 𝕜 : ℂ) ≠ 0 := by exact_mod_cast (realDegree_pos₁₀ (𝕜 := 𝕜)).ne'
  have : ft b (hz p b Φ c) = fun ζ => ((dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} / (dk 𝕜 : ℂ) ^ Fintype.card ι) * schwartzSubtypeSlice p (-c) (ftS b Φ) ζ := by
    funext ζ
    rw [schwartzSubtypeSlice_apply, coe_schwartzFourierTransform, ft_jn_eq_integral_hz]
    show (dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * _ = _
    field_simp
  rw [this]
  exact (int_Φ _).const_mul _
theorem slice_of (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (c : {i // p i} → 𝕜) (z : {i // ¬p i} → 𝕜)
    (hinv : ft (!b) (ft b (hz p b Φ c)) = hz p b Φ c) :
    (dk 𝕜 : ℂ) ^ Fintype.card {i // p i} * ∫ y, Φ (jn p y z) * ps (!b) (c ⬝ᵥ y) =
      (dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * ∫ ζ, ft b Φ (jn p (-c) ζ) * ps (!b) (z ⬝ᵥ ζ) := by
  have k := congrFun hinv z
  have e1 : (∫ y, Φ (jn p y z) * ps (!b) (c ⬝ᵥ y)) = hz p b Φ c z := rfl
  have h1 : ∀ ζ, ft b (hz p b Φ c) ζ = (dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * ∫ z, hz p b Φ c z * ps b (z ⬝ᵥ ζ) := fun ζ => rfl
  rw [e1, ← k]
  show (dk 𝕜 : ℂ) ^ Fintype.card {i // p i} * ((dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * ∫ ζ, ft b (hz p b Φ c) ζ * ps (!b) (ζ ⬝ᵥ z)) = _
  simp only [h1, ft_jn_eq_integral_hz, dotProduct_comm z, mul_assoc, integral_const_mul]
  rw [← card_split p, pow_add]; ring

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open scoped InnerProductSpace FourierTransform
variable {ι : Type} [Fintype ι]
abbrev EuclideanCoordinateSpace (𝕜 : Type) [RCLike 𝕜] (ι : Type) := PiLp 2 (fun _ : ι => 𝕜)
instance : MeasurableSpace (EuclideanCoordinateSpace 𝕜 ι) := borel _
instance : BorelSpace (EuclideanCoordinateSpace 𝕜 ι) := ⟨rfl⟩
def toE : (ι → 𝕜) ≃L[ℝ] EuclideanCoordinateSpace 𝕜 ι := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => 𝕜)).symm
theorem measurePreserving_toEuclidean : MeasurePreserving (toE : (ι → 𝕜) → EuclideanCoordinateSpace 𝕜 ι) := by
  have := (toE (𝕜 := 𝕜) (ι := ι)).isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (ι → 𝕜)).map toE) volume
  refine ⟨toE.continuous.measurable, ?_⟩
  have k := (toE (𝕜 := 𝕜) (ι := ι)).toHomeomorph.measurableEmbedding.integral_map (μ := volume)
    fun v => Real.exp (-1 * ‖v‖ ^ 2)
  erw [h, integral_smul_nnreal_measure] at k
  have e : ∀ y : ι → 𝕜, Real.exp (-1 * ‖toE y‖ ^ 2) = ∏ i, Real.exp (-1 * ‖y i‖ ^ 2) := fun y => by
    rw [← Real.exp_sum, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; rfl
  erw [integral_congr_ae (.of_forall e)] at k
  rw [integral_fintype_prod_volume_eq_pow (fun v : 𝕜 => Real.exp (-1 * ‖v‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos, GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos,
    ← toE.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, ← Real.rpow_mul_natCast (by positivity)] at k
  have p : (0 : ℝ) < (Real.pi / 1) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2 * Fintype.card ι) := by positivity
  rw [show ((∑ _i : ι, Module.finrank ℝ 𝕜 : ℕ) : ℝ) / 2 = (Module.finrank ℝ 𝕜 : ℝ) / 2 * Fintype.card ι by simp; ring,
    NNReal.smul_def, smul_eq_mul, mul_eq_right₀ p.ne', NNReal.coe_eq_one] at k
  rw [h, k, one_smul]
def cj : (ι → 𝕜) ≃L[ℝ] (ι → 𝕜) := ContinuousLinearEquiv.piCongrRight fun _ => RCLike.conjLIE.toContinuousLinearEquiv
theorem measurePreserving_coordinate_conj : MeasurePreserving (cj : (ι → 𝕜) → ι → 𝕜) :=
  measurePreserving_pi _ _ fun _ => (RCLike.conjLIE (K := 𝕜)).measurePreserving
theorem inn (x y : ι → 𝕜) : ⟪toE x, toE (cj y)⟫_ℝ = RCLike.re (x ⬝ᵥ y) := by
  rw [PiLp.inner_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ⟪x i, conj (y i)⟫_ℝ = _
  rw [real_inner_comm]
  show RCLike.re (inner 𝕜 (conj (y i)) (x i)) = _
  simp
theorem ft_eq_mul_fourierIntegral (b : Bool) (f : (ι → 𝕜) → ℂ) (y : ι → 𝕜) : ft b f y =
    (dk 𝕜 : ℂ) ^ Fintype.card ι * 𝓕 (f ∘ toE.symm) (toE (cj ((-(SchwartzFourierTransform.sg b * dk 𝕜) : ℝ) • y))) := by
  rw [ft, Real.fourier_eq, ← measurePreserving_toEuclidean.integral_comp toE.toHomeomorph.measurableEmbedding]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inn, SchwartzFourierTransform.ps_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Function.comp,
    ContinuousLinearEquiv.symm_apply_apply, dotProduct_smul, RCLike.smul_re]
  rw [mul_comm]; congr 2; push_cast; ring
theorem dk_eq_one_or_eq_two : dk 𝕜 = 1 ∨ dk 𝕜 = 2 := by
  have := SchwartzFourierTransform.realDegree_pos₁₀ (𝕜 := 𝕜); have : dk 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜; omega
theorem fourier_inversion_of_integrable (b : Bool) {f : (ι → 𝕜) → ℂ} (hc : Continuous f) (hi : Integrable f) (hi' : Integrable (ft b f)) :
    ft (!b) (ft b f) = f := by
  funext z
  set R : ℝ := -(SchwartzFourierTransform.sg b * dk 𝕜) with hR
  have d0 : (dk 𝕜 : ℝ) ≠ 0 := by exact_mod_cast (SchwartzFourierTransform.realDegree_pos₁₀ (𝕜 := 𝕜)).ne'
  have d1 : (dk 𝕜 : ℂ) ≠ 0 := by exact_mod_cast (SchwartzFourierTransform.realDegree_pos₁₀ (𝕜 := 𝕜)).ne'
  have R0 : R ≠ 0 := neg_ne_zero.2 (mul_ne_zero (SchwartzFourierTransform.sign_ne_zero₂ b) d0)
  have mp := measurePreserving_toEuclidean.comp (measurePreserving_coordinate_conj (𝕜 := 𝕜) (ι := ι))
  have me : MeasurableEmbedding (toE ∘ cj : (ι → 𝕜) → EuclideanCoordinateSpace 𝕜 ι) :=
    toE.toHomeomorph.measurableEmbedding.comp cj.toHomeomorph.measurableEmbedding
  have i1 : Integrable (f ∘ toE.symm : EuclideanCoordinateSpace 𝕜 ι → ℂ) :=
    (measurePreserving_toEuclidean.integrable_comp_emb toE.toHomeomorph.measurableEmbedding).1 (hi.congr (.of_forall fun x => by simp))
  have i2 : Integrable (𝓕 (f ∘ toE.symm : EuclideanCoordinateSpace 𝕜 ι → ℂ)) := by
    rw [← mp.integrable_comp_emb me, ← integrable_comp_smul_iff _ _ R0]
    refine (integrable_const_mul_iff (pow_ne_zero (Fintype.card ι) d1).isUnit _).1 ?_
    exact hi'.congr (.of_forall fun y => ft_eq_mul_fourierIntegral b f y)
  have k := congrFun ((hc.comp toE.symm.continuous).fourierInv_fourier_eq i1 i2) (toE z)
  rw [Real.fourierInv_eq, ← mp.integral_comp me] at k
  have k2 := Measure.integral_comp_smul (volume : Measure (ι → 𝕜)) (fun y => 𝐞 ⟪(toE ∘ cj) y, toE z⟫_ℝ •
    𝓕 (f ∘ toE.symm : EuclideanCoordinateSpace 𝕜 ι → ℂ) ((toE ∘ cj) y)) R
  rw [k] at k2
  have e : ∀ y, ft b f y * ps (!b) (y ⬝ᵥ z) = (dk 𝕜 : ℂ) ^ Fintype.card ι * (𝐞 ⟪(toE ∘ cj) (R • y), toE z⟫_ℝ •
      𝓕 (f ∘ toE.symm : EuclideanCoordinateSpace 𝕜 ι → ℂ) ((toE ∘ cj) (R • y))) := fun y => by
    rw [ft_eq_mul_fourierIntegral, Function.comp, real_inner_comm, inn, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, SchwartzFourierTransform.ps_eq,
      mul_assoc, mul_comm (Complex.exp _), dotProduct_smul, RCLike.smul_re, dotProduct_comm]
    congr 3
    rw [hR]; cases b <;> simp [SchwartzFourierTransform.sg] <;> ring
  rw [ft]
  simp only [e]
  rw [integral_const_mul, k2, Module.finrank_pi_fintype, abs_inv, abs_pow]
  have : |R| = dk 𝕜 := by rw [hR]; cases b <;> simp [SchwartzFourierTransform.sg]
  rw [this]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Function.comp, ContinuousLinearEquiv.symm_apply_apply,
    Complex.real_smul]
  change _ * (_ * (((((dk 𝕜 : ℝ) ^ (Fintype.card ι * dk 𝕜))⁻¹ : ℝ) : ℂ) * _)) = _
  push_cast
  rcases dk_eq_one_or_eq_two (𝕜 := 𝕜) with h | h <;> rw [h]
  · simp
  · rw [pow_mul]; push_cast; field_simp
end ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem slice (p : ι → Prop) (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) (z : {i // ¬p i} → 𝕜) (c : {i // p i} → 𝕜) :
    (dk 𝕜 : ℂ) ^ Fintype.card {i // p i} * ∫ y, Φ (jn p y z) * ps (!b) (c ⬝ᵥ y) =
      (dk 𝕜 : ℂ) ^ Fintype.card {i // ¬p i} * ∫ ζ, ft b Φ (jn p (-c) ζ) * ps (!b) (z ⬝ᵥ ζ) :=
  slice_of b Φ c z (EuclideanFourierIntegrals.fourier_inversion_of_integrable b (continuous_hz b Φ c) (integrable_partialFourier_schwartz b Φ c) (integrable_ft_hz b Φ c))
theorem schwartz_fourier_inversion (b : Bool) (Φ : SchwartzMap (ι → 𝕜) ℂ) : ftS (!b) (ftS b Φ) = Φ := by
  ext x
  rw [coe_schwartzFourierTransform, coe_schwartzFourierTransform]
  exact congrFun (EuclideanFourierIntegrals.fourier_inversion_of_integrable b Φ.continuous (int_Φ Φ) (by rw [← coe_schwartzFourierTransform]; exact int_Φ _)) x

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def cu (𝕜 : Type) [RCLike 𝕜] (n m : ℕ) : (Fin n × Fin m → 𝕜) ≃L[ℝ] (Fin n → Fin m → 𝕜) :=
  (LinearEquiv.curry ℝ 𝕜 (Fin n) (Fin m)).toContinuousLinearEquiv
@[simp] theorem matrixCurry_apply (x : Fin n × Fin m → 𝕜) (i j) : cu 𝕜 n m x i j = x (i, j) := rfl
theorem measurePreserving_cu : MeasurePreserving (cu 𝕜 n m) volume volume := by
  set e : (Fin n × Fin m → 𝕜) ≃ᵐ (Fin n → Fin m → 𝕜) := (cu 𝕜 n m).toHomeomorph.toMeasurableEquiv with he
  have h : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [e.symm.map_apply]
    have : e.symm ⁻¹' (Set.pi univ s) = Set.pi univ fun i => Set.pi univ fun j => s (i, j) := by
      ext x
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Prod.forall]
      exact Iff.rfl
    rw [this, volume_pi_pi]
    simp only [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  exact h.symm
def dm (x y : Fin n → Fin m → 𝕜) : 𝕜 := ∑ i, x i ⬝ᵥ y i
theorem matrixDot_curry (x y : Fin n × Fin m → 𝕜) : dm (cu 𝕜 n m x) (cu 𝕜 n m y) = x ⬝ᵥ y := by
  simp only [dm, dotProduct, Fintype.sum_prod_type]; rfl
theorem matrixFourierTransform_curry (b : Bool) (Φ : (Fin n → Fin m → 𝕜) → ℂ) (w : Fin n × Fin m → 𝕜) :
    matrixFourierTransform b Φ (cu 𝕜 n m w) = ft b (Φ ∘ cu 𝕜 n m) w := by
  simp only [matrixFourierTransform, ft, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [← measurePreserving_cu.integral_comp (cu 𝕜 n m).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := matrixDot_curry x w
  simp only [dm] at this
  simp only [Function.comp, this]
def ml (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) : (Fin n → Fin m → 𝕜) →ₗ[𝕜] (Fin n → Fin m → 𝕜) where
  toFun x := of.symm (A * of x * B)
  map_add' x y := by
    show of.symm (A * (of x + of y) * B) = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c x := by
    show of.symm (A * (c • of x) * B) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem ml_apply₂ (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (x) : ml A B x = of.symm (A * of x * B) := rfl
theorem det_mulLeftRight (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) :
    LinearMap.det (ml A B) = A.det ^ m * B.det ^ n := by
  let e : (Fin n × Fin m → 𝕜) ≃ₗ[𝕜] (Fin n → Fin m → 𝕜) := LinearEquiv.curry 𝕜 𝕜 (Fin n) (Fin m)
  have h : ml A B = e.toLinearMap ∘ₗ Matrix.toLin' (kroneckerMap (· * ·) A Bᵀ) ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    funext i j
    have e1 : (e.toLinearMap ∘ₗ Matrix.toLin' (kroneckerMap (· * ·) A Bᵀ) ∘ₗ e.symm.toLinearMap) x i j =
        ((kroneckerMap (· * ·) A Bᵀ) *ᵥ (fun q : Fin n × Fin m => x q.1 q.2)) (i, j) := rfl
    rw [e1]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    show (A * of x * B) i j = _
    simp only [Matrix.mul_apply, Finset.sum_mul, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h, LinearMap.det_conj, LinearMap.det_toLin', det_kronecker, det_transpose]
  simp
theorem abs_det_restrictScalars_ml (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) :
    |LinearMap.det ((ml A B).restrictScalars ℝ)| = (‖A.det‖ ^ (dk 𝕜 * m) * ‖B.det‖ ^ (dk 𝕜 * n)) := by
  rw [LinearMap.det_restrictScalars, LocalHarmonicAnalysis.Lr.A.abs_norm, det_mulLeftRight, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm n]
theorem integral_comp_mulLeftRight {A : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (F : (Fin n → Fin m → 𝕜) → ℂ) :
    ∫ ξ, F (ml A B ξ) = (((‖A.det‖ ^ (dk 𝕜 * m) * ‖B.det‖ ^ (dk 𝕜 * n))⁻¹ : ℝ) : ℂ) * ∫ ξ, F ξ := by
  have : (volume : Measure (Fin m → 𝕜)).IsAddHaarMeasure := inferInstance
  have : (volume : Measure (Fin n → Fin m → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have p : 0 < ‖A.det‖ ^ (dk 𝕜 * m) * ‖B.det‖ ^ (dk 𝕜 * n) := by
    have := norm_pos_iff.2 hA; have := norm_pos_iff.2 hB; positivity
  have d0 : LinearMap.det ((ml A B).restrictScalars ℝ) ≠ 0 := by
    rw [← abs_ne_zero, abs_det_restrictScalars_ml]; exact p.ne'
  let E := ((ml A B).restrictScalars ℝ).equivOfDetNeZero d0
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → Fin m → 𝕜)) d0
  rw [abs_inv, abs_det_restrictScalars_ml] at hm
  have e := E.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map (μ := volume) F
  have e2 : (volume : Measure (Fin n → Fin m → 𝕜)).map E.toContinuousLinearEquiv.toHomeomorph =
      (volume : Measure (Fin n → Fin m → 𝕜)).map ((ml A B).restrictScalars ℝ) := rfl
  rw [e2, hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at e
  simpa [Complex.real_smul, E] using e.symm

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem dm_eq_trace_mul_transpose (x y : Fin n → Fin m → 𝕜) : dm x y = trace (of x * (of y)ᵀ) := by
  simp [dm, dotProduct, Matrix.trace, Matrix.mul_apply]
theorem dm_ml_eq_dm_ml_transpose (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (x y : Fin n → Fin m → 𝕜) :
    dm (ml A B x) y = dm x (ml Aᵀ Bᵀ y) := by
  rw [dm_eq_trace_mul_transpose, dm_eq_trace_mul_transpose]
  simp only [ml_apply₂, of_apply, Equiv.apply_symm_apply, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem mulLeftRight_mulLeftRight (A A' : Matrix (Fin n) (Fin n) 𝕜) (B B' : Matrix (Fin m) (Fin m) 𝕜) (x : Fin n → Fin m → 𝕜) :
    ml A B (ml A' B' x) = ml (A * A') (B' * B) x := by
  simp only [ml_apply₂, Equiv.apply_symm_apply, Matrix.mul_assoc]
theorem mulLeftRight_one_one (x : Fin n → Fin m → 𝕜) : ml 1 1 x = x := by simp [ml_apply₂]
theorem gt_mul (a : G 𝕜 n) : a.valᵀ * (tr a).val = 1 := by
  show a.valᵀ * (a⁻¹).valᵀ = 1
  rw [← transpose_mul, ← Units.val_mul]; simp
theorem mul_gt (a : G 𝕜 n) : (tr a).val * a.valᵀ = 1 := by
  show (a⁻¹).valᵀ * a.valᵀ = 1
  rw [← transpose_mul, ← Units.val_mul]; simp
theorem dm_ml_ml_tr_eq (a : G 𝕜 n) (c : G 𝕜 m) (ξ η : Fin n → Fin m → 𝕜) :
    dm (ml a.val c.val ξ) (ml (tr a).val (tr c).val η) = dm ξ η := by
  rw [dm_ml_eq_dm_ml_transpose, mulLeftRight_mulLeftRight, gt_mul, mul_gt, mulLeftRight_one_one]
theorem det_ne' (a : G 𝕜 n) : a.val.det ≠ 0 := (Matrix.isUnits_det_units a).ne_zero
theorem matrixFourierTransform_comp_mulLeftRight (b : Bool) (Φ : (Fin n → Fin m → 𝕜) → ℂ) (a : G 𝕜 n) (c : G 𝕜 m) (η : Fin n → Fin m → 𝕜) :
    matrixFourierTransform b (fun ξ => Φ (ml a.val c.val ξ)) η =
      (((‖a.val.det‖ ^ (dk 𝕜 * m) * ‖c.val.det‖ ^ (dk 𝕜 * n))⁻¹ : ℝ) : ℂ) * matrixFourierTransform b Φ (ml (tr a).val (tr c).val η) := by
  have k := integral_comp_mulLeftRight (det_ne' a) (det_ne' c) (fun x => Φ x * ps b (dm x (ml (tr a).val (tr c).val η)))
  simp only [dm_ml_ml_tr_eq] at k
  simp only [matrixFourierTransform]
  rw [mul_left_comm]
  congr 1

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem glDet_ne_zero (g : G 𝕜 n) : dt g ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem determinant_map_mul (g h : G 𝕜 n) : dt (g * h) = dt g * dt h := by simp [dt, Matrix.det_mul]
theorem glDet_inv (g : G 𝕜 n) : dt g⁻¹ = (dt g)⁻¹ := by
  have : dt g * dt g⁻¹ = 1 := by rw [← determinant_map_mul]; simp [dt]
  exact eq_inv_of_mul_eq_one_right this
theorem ab_add {x : 𝕜} (hx : x ≠ 0) (a b : ℂ) : ab x (a + b) = ab x a * ab x b := by
  have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  unfold ab; rw [mul_add, Complex.cpow_add _ _ h]
theorem ab_mul (x y : 𝕜) (s : ℂ) : ab (x * y) s = ab x s * ab y s := by
  unfold ab
  rw [norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
theorem ab_zero (x : 𝕜) : ab x 0 = 1 := by simp [ab]
theorem ab_ne {x : 𝕜} (hx : x ≠ 0) (a : ℂ) : ab x a ≠ 0 := fun h => by
  have := ab_add hx a (-a); rw [add_neg_cancel, ab_zero, h] at this; simp at this
theorem ab_nrm {x : 𝕜} (hx : x ≠ 0) (a : ℂ) : ‖ab x a‖ = ‖x‖ ^ (dk 𝕜 * a.re) := by
  unfold ab; rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hx)]; simp
theorem measurable_absPow (a : ℂ) : Measurable fun x : 𝕜 => ab x a := by
  unfold ab; exact (Complex.measurable_ofReal.comp measurable_norm).pow_const _
theorem continuous_glDet : Continuous (dt : G 𝕜 n → 𝕜) := Units.continuous_val.matrix_det
theorem lr_c : Continuous (lr : G 𝕜 n → Fin n → 𝕜) := continuous_const.matrix_vecMul Units.continuous_val
theorem tr_c : Continuous (tr : G 𝕜 n → G 𝕜 n) := Units.continuous_iff.2
  ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
theorem tr_mul (x y : G 𝕜 n) : tr (x * y) = tr x * tr y := Units.ext (by
  show ((x * y)⁻¹).valᵀ = (x⁻¹).valᵀ * (y⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem lr_uni {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g : G 𝕜 n) : lr (u * g) = lr g := by
  have : SymplecticTransfer.eA n 𝕜 ᵥ* u.val = SymplecticTransfer.eA n 𝕜 := funext fun j => by
    have hn : n - 1 < n := by have := j.2; omega
    rw [vecMul, dotProduct, Finset.sum_eq_single ⟨n - 1, hn⟩]
    · rw [hu _ _ (by show j.val ≤ n - 1; omega)]
      have : n - 1 + 1 = n := by omega
      simp only [SymplecticTransfer.eA, this, if_true, one_mul, one_apply, Fin.ext_iff]
      congr 1; ext; omega
    · intro b _ hb
      have : ¬ (b.val + 1 = n) := fun h => hb (Fin.ext (by show b.val = n - 1; omega))
      simp [SymplecticTransfer.eA, this]
    · simp
  rw [lr, Units.val_mul, ← vecMul_vecMul, this, lr]
theorem glDet_unipotent_mul {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g : G 𝕜 n) : dt (u * g) = dt g := by
  rw [determinant_map_mul, dt, hu.det, one_mul]
theorem ps_neg (b : Bool) (x : 𝕜) : ps b x * ps (!b) x = 1 := by
  unfold ps; rw [← Complex.exp_add]; cases b <;> simp
theorem gauge_nonneg_gl (β : ℝ) (N : ℕ) (g : G 𝕜 n) : 0 ≤ gg β N g := by
  have h : ∀ a, 0 ≤ dI g a := fun a => norm_nonneg _
  refine mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (h a) _)
    (Real.rpow_nonneg (le_max_of_le_left (h a)) _)) (Finset.prod_nonneg fun p _ => ?_)
  have := h p.1.1; have := h p.1.2; positivity
instance : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
def mv (x : G 𝕜 n) : Fin n → Fin n → 𝕜 := fun a b => x.val a b
theorem mv_c : Continuous (mv : G 𝕜 n → _) := (Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜) :)
structure Dec (K : (Fin n → Fin n → 𝕜) → (Fin n → 𝕜) → ℂ) : Prop where
  ms : Measurable (Function.uncurry K)
  bd : ∀ N M : ℕ, ∃ C : ℝ, ∀ x η, ‖K x η‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹ * ((1 + ‖η‖) ^ M)⁻¹
def DoubleZetaIntegrand (W V : G 𝕜 n → ℂ) (τ : G 𝕜 n → G 𝕜 n) (K : (Fin n → Fin n → 𝕜) → (Fin n → 𝕜) → ℂ) (s : ℂ) (χ : 𝕜 → ℂ)
    (t x : G 𝕜 n) : ℂ :=
  W t * V (τ t * x) * K (mv x) (lr t) * ab (dt t) s * (χ (dt x) * ab (dt x) ((n - 1) / 2))
theorem measurable_uncurry_FF {W V : G 𝕜 n → ℂ} {τ K s χ} (hW : Continuous W) (hV : Continuous V) (hτ : Continuous τ) (hK : Dec K)
    (hχ : Measurable χ) : Measurable (Function.uncurry (DoubleZetaIntegrand W V τ K s χ)) := by
  have d1 : Measurable fun p : G 𝕜 n × G 𝕜 n => dt p.1 := (continuous_glDet.comp continuous_fst).measurable
  have d2 : Measurable fun p : G 𝕜 n × G 𝕜 n => dt p.2 := (continuous_glDet.comp continuous_snd).measurable
  have k : Measurable fun p : G 𝕜 n × G 𝕜 n => K (mv p.2) (lr p.1) :=
    hK.ms.comp ((mv_c.comp continuous_snd).prodMk (lr_c.comp continuous_fst)).measurable
  exact ((((hW.comp continuous_fst).measurable.mul
    (hV.comp ((hτ.comp continuous_fst).mul continuous_snd)).measurable).mul k).mul ((measurable_absPow s).comp d1)).mul
    ((hχ.comp d2).mul ((measurable_absPow _).comp d2))
theorem integrable_doubleZetaIntegrand (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) {b b' : Bool} {α α' r : ℝ} {W V : G 𝕜 n → ℂ} {τ K} {s : ℂ} {χ : 𝕜 → ℂ}
    (h0 : 0 ≤ α) (h0' : 0 ≤ α') (hW : WhittakerWithSharpGauge b α W) (hV : WhittakerWithSharpGauge b' α' V) (hτ : Continuous τ)
    (hg : ∀ β t, gg β 0 (τ t) = gg β 0 t) (hK : Dec K) (hχ : Measurable χ)
    (hn : ∀ x, x ≠ 0 → ‖χ x‖ = ‖x‖ ^ (dk 𝕜 * r)) (hs : α + α' < s.re) (hr : α' < r) :
    Integrable (Function.uncurry (DoubleZetaIntegrand W V τ K s χ)) ((νS 𝕜 n).prod (μG 𝕜 n)) := by
  have := (hw 𝕜 n).1
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε > (0 : ℝ), (α + ε) + (α' + ε) < s.re ∧ α' + ε < r :=
    ⟨min ((s.re - α - α') / 3) ((r - α') / 2), lt_min (by linarith) (by linarith),
      by have := min_le_left ((s.re - α - α') / 3) ((r - α') / 2); linarith,
      by have := min_le_right ((s.re - α - α') / 3) ((r - α') / 2); linarith⟩
  obtain ⟨N1, -, i1⟩ := (hI 𝕜 n (α + ε) (α' + ε) s.re (by linarith) (by linarith)).1 e1
  obtain ⟨N3, C3, i3⟩ := (hI 𝕜 n (α' + ε) 0 r (by linarith) le_rfl).2 e2
  obtain ⟨CW, bW⟩ := hW.bd ε e0 N1
  obtain ⟨CV, bV⟩ := hV.bd ε e0 0
  obtain ⟨CK, bK⟩ := hK.bd N3 N1
  have hm := measurable_uncurry_FF (s := s) hW.cont hV.cont hτ hK hχ
  set A : G 𝕜 n → ℝ := fun t => |CW| * |CV| * |CK| * (gg (α + ε) N1 t * ((1 + ‖lr t‖) ^ N1)⁻¹ * ‖dt t‖ ^ (dk 𝕜 * s.re))
  set B : G 𝕜 n → G 𝕜 n → ℝ := fun t x => ((1 + ‖fun a b => x.val a b‖) ^ N3)⁻¹ * gg (α' + ε) 0 (t * x) *
    ‖dt x‖ ^ (dk 𝕜 * (r + (n - 1) / 2))
  have A0 : ∀ t, 0 ≤ A t := fun t => by have := gauge_nonneg_gl (α + ε) N1 t; positivity
  have bd : ∀ t x, ‖DoubleZetaIntegrand W V τ K s χ t x‖ ≤ A t * B (τ t) x := fun t x => by
    have g1 := gauge_nonneg_gl (α + ε) N1 t
    have g2 := gauge_nonneg_gl (α' + ε) 0 (τ t * x)
    have a1 : ‖W t‖ ≤ |CW| * gg (α + ε) N1 t := (bW t).trans (by gcongr; exact le_abs_self _)
    have a2 : ‖V (τ t * x)‖ ≤ |CV| * gg (α' + ε) 0 (τ t * x) := (bV _).trans (by gcongr; exact le_abs_self _)
    have a3 : ‖K (mv x) (lr t)‖ ≤ |CK| * ((1 + ‖mv x‖) ^ N3)⁻¹ * ((1 + ‖lr t‖) ^ N1)⁻¹ :=
      (bK _ _).trans (by gcongr; exact le_abs_self _)
    have a4 : ‖χ (dt x) * ab (dt x) ((n - 1) / 2)‖ = ‖dt x‖ ^ (dk 𝕜 * (r + (n - 1) / 2)) := by
      rw [norm_mul, hn _ (glDet_ne_zero x), ab_nrm (glDet_ne_zero x), ← Real.rpow_add (norm_pos_iff.2 (glDet_ne_zero x)), ← mul_add]
      congr 3
      rw [show ((n : ℂ) - 1) / 2 = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [DoubleZetaIntegrand, norm_mul, a4, norm_mul, norm_mul, norm_mul, ab_nrm (glDet_ne_zero t)]
    calc _ ≤ |CW| * gg (α + ε) N1 t * (|CV| * gg (α' + ε) 0 (τ t * x)) *
          (|CK| * ((1 + ‖mv x‖) ^ N3)⁻¹ * ((1 + ‖lr t‖) ^ N1)⁻¹) * ‖dt t‖ ^ (dk 𝕜 * s.re) *
          ‖dt x‖ ^ (dk 𝕜 * (r + (n - 1) / 2)) := by gcongr
      _ = _ := by simp only [A, B]; unfold mv; ring
  have i4 : ∀ t, Integrable (DoubleZetaIntegrand W V τ K s χ t) (μG 𝕜 n) := fun t =>
    ((i3 (τ t)).1.const_mul (A t)).mono' hm.of_uncurry_left.aestronglyMeasurable (.of_forall (bd t))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall i4, ?_⟩
  refine (i1.const_mul (|CW| * |CV| * |CK| * C3)).mono' hm.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  calc _ ≤ ∫ x, A t * B (τ t) x ∂μG 𝕜 n := integral_mono (i4 t).norm ((i3 (τ t)).1.const_mul (A t)) (bd t)
    _ ≤ A t * (C3 * gg (α' + ε) 0 (τ t)) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (i3 (τ t)).2 (A0 t)
    _ = _ := by rw [hg]; simp only [A]; ring
theorem shear (hw : IwasawaMeasureFormula) {F : G 𝕜 n → G 𝕜 n → ℂ} (hm : Measurable (Function.uncurry F))
    (hN : ∀ u, SymplecticTransfer.UniT u → ∀ t x, F (u * t) x = F t x) (hi : Integrable (Function.uncurry F) ((νS 𝕜 n).prod (μG 𝕜 n))) :
    ∫ m, ∫ x, F (m * x⁻¹) x ∂μG 𝕜 n ∂νS 𝕜 n = ∫ x, ∫ t, F t x ∂νS 𝕜 n ∂μG 𝕜 n := by
  obtain ⟨h1, -, -, -, -, -, h7, h8⟩ := hw 𝕜 n
  have hm' : Measurable (Function.uncurry fun m x => F (m * x⁻¹) x) :=
    hm.comp ((continuous_fst.mul continuous_snd.inv).prodMk continuous_snd).measurable
  have hi' : Integrable (Function.uncurry fun m x => F (m * x⁻¹) x) ((νS 𝕜 n).prod (μG 𝕜 n)) := by
    refine ⟨hm'.aestronglyMeasurable, ?_⟩
    have := hi.2
    rw [HasFiniteIntegral, lintegral_prod_symm' _ hm.enorm] at this
    rw [HasFiniteIntegral, lintegral_prod_symm' _ hm'.enorm]
    convert this using 2
    funext x
    exact (h7 (fun t => ‖F t x‖ₑ) ⟨hm.of_uncurry_right.enorm, fun u hu g => by simp only [hN u hu]⟩).1 x⁻¹
  rw [integral_integral_swap hi']
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (h8 (fun t => F t x) hm.of_uncurry_right fun u hu g => hN u hu g x).1 x⁻¹
end ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def snc (x : Fin n → Fin n → 𝕜) (y : Fin n → 𝕜) : Fin n → Fin (n + 1) → 𝕜 := fun r => Fin.snoc (x r) (y r)
def pY (b : Bool) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (x : Fin n → Fin n → 𝕜) (η : Fin n → 𝕜) : ℂ :=
  ∫ y, Φ (snc x y) * ps b (η ⬝ᵥ y)
theorem augmentedRows_blockEmbed_eq_snoc (h m : G 𝕜 n) (y : Fin n → 𝕜) : hy h y (em m) = snc (mv (h * m)) y := by
  funext r c
  simp only [hy, em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, mul_apply, of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, snc]
  induction c using Fin.lastCases with
  | last => simp [one_apply, Fin.castSucc_ne_last]
  | cast c => simp [one_apply, (Fin.castSucc_ne_last c).symm, mv, mul_apply]
theorem glDet_blockEmbed (m : G 𝕜 n) : dt (em m) = dt m := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
theorem zetaIntegral_godement_eq_double_integral (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) {b : Bool} {α α' r : ℝ} {W w : G 𝕜 n → ℂ} {Φ} {s : ℂ} {χ χs : 𝕜 → ℂ}
    (h0 : 0 ≤ α) (h0' : 0 ≤ α') (hW : WhittakerWithSharpGauge b α W) (hV : WhittakerWithSharpGauge (!b) α' w) (hK : Dec (pY (!b) Φ)) (hχ : Measurable χs)
    (h1 : χ 1 = 1) (hm : ∀ x y, x ≠ 0 → y ≠ 0 → χ (x * y) = χ x * χ y) (he : ∀ x, x ≠ 0 → χs x = χ x * ab x s)
    (hn : ∀ x, x ≠ 0 → ‖χs x‖ = ‖x‖ ^ (dk 𝕜 * r)) (hs : α + α' < s.re) (hr : α' < r) :
    AdjacentRankRankinSelbergIntegral s (God b χ W Φ) w = ∫ x, ∫ t, DoubleZetaIntegrand W w id (pY (!b) Φ) s χs t x ∂νS 𝕜 n ∂μG 𝕜 n := by
  have := (hw 𝕜 n).2.2.2.1
  rw [← shear hw (measurable_uncurry_FF hW.cont hV.cont continuous_id hK hχ) ?_
    (integrable_doubleZetaIntegrand hw hI h0 h0' hW hV continuous_id (fun _ _ => rfl) hK hχ hn hs hr)]
  · refine integral_congr_ae (.of_forall fun m => ?_)
    show God b χ W Φ (em m) * w m * _ = _
    rw [God, ← integral_mul_right_eq_self _ m⁻¹, ← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨t, rfl⟩ : ∃ t, m = t * x := ⟨m * x⁻¹, by simp⟩
    have e1 : x * (t * x)⁻¹ = t⁻¹ := by simp
    have e2 : t⁻¹ * (t * x) = x := by simp
    simp only [augmentedRows_blockEmbed_eq_snoc, glDet_blockEmbed, e1, e2, inv_inv, mul_inv_cancel_right, DoubleZetaIntegrand, id, he _ (glDet_ne_zero x)]
    have e3 : χ (dt (t * x)) * χ (dt t⁻¹) = χ (dt x) := by
      rw [← hm _ _ (glDet_ne_zero _) (glDet_ne_zero _), mul_comm, ← determinant_map_mul, e2]
    have e4 : ab (dt (t * x)) ((n - 1) / 2) * ab (dt t⁻¹) ((n - 1) / 2) = ab (dt x) ((n - 1) / 2) := by
      rw [← ab_mul, mul_comm, ← determinant_map_mul, e2]
    have e5 : ab (dt (t * x)) (n / 2) * ab (dt (t * x)) (s - 1 / 2) =
        ab (dt t) s * ab (dt x) s * ab (dt (t * x)) ((n - 1) / 2) := by
      rw [← ab_mul, ← determinant_map_mul, ← ab_add (glDet_ne_zero _), ← ab_add (glDet_ne_zero _)]; congr 1; ring
    rw [← e3, ← e4]
    unfold pY
    linear_combination (χ (dt (t * x)) * χ (dt t⁻¹) * ab (dt t⁻¹) ((n - 1) / 2) * W t * w (t * x) *
      ∫ y, Φ (snc (mv x) y) * ps (!b) (lr t ⬝ᵥ y)) * e5
  · intro u hu t x
    simp only [DoubleZetaIntegrand, id, mul_assoc u, hW.ne u hu, hV.ne u hu, lr_uni hu, glDet_unipotent_mul hu]
    rw [mul_mul_mul_comm (ps b _), ps_neg, one_mul]
def SchwartzFourierProperties : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)), (∀ b, Dec (pY b Φ)) ∧ Dec (fun x η => Φ (snc x η)) ∧
  (∀ x, ∃ Θ : SchwartzMap (Fin n → 𝕜) ℂ, ⇑Θ = pY false Φ x ∧ ft true Θ = fun η => ((dk 𝕜 : ℂ) ^ n)⁻¹ * Φ (snc x η)) ∧
  (∃ Φ' : SchwartzMatrixSpace 𝕜 n (n + 1), ⇑Φ' = fun ξ => matrixFourierTransform true Φ (-ξ)) ∧
  ∀ η, ∃ Θ : SchwartzMatrixSpace 𝕜 n n, (∀ x, Θ x = Φ (snc x η)) ∧
    ∀ x, pY true (fun ξ => matrixFourierTransform true Φ (-ξ)) x η = ((dk 𝕜 : ℂ) ^ n)⁻¹ * matrixFourierTransform true Θ (-x)
theorem tr_neg (x : G 𝕜 n) : tr (-x) = -tr x := Units.ext (by
  show ((-x)⁻¹).valᵀ = -(x⁻¹).valᵀ
  rw [inv_neg, Units.val_neg, transpose_neg])
theorem core (hF : SchwartzFourierProperties) (hw : IwasawaMeasureFormula) (hB : WhB) (hI : GaugeIntegrability₂) (hD : Dual) (C : CF 𝕜) {α α' : ℝ} (i) {u s c₁ c₂ σ : ℂ}
    {W w : G 𝕜 n → ℂ} (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hu : |u.re| ≤ α) (h0' : 0 ≤ α') (hs : α + α' < s.re) (hs' : s.re < 1 - α - α')
    (hW : WhittakerWithSharpGauge true α W) (hV : WhittakerWithSharpGauge false α' w) (hσ : Sg σ w) (h1 : EqualRankFunctionalEquation₂ s c₁ W w) (h2 : GodementJacquetEquation (C.ch i (u + s)) c₂ w) :
    AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (God true (C.ch i u) W Φ)) (contragredientWhittaker w) = σ * c₁ * c₂ * AdjacentRankRankinSelbergIntegral s (God true (C.ch i u) W Φ) w := by
  have h0 : 0 ≤ α := (abs_nonneg _).trans hu
  have := (hw 𝕜 n).1
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨k1, k2, k3, ⟨Φ', e'⟩, k5⟩ := hF 𝕜 n Φ
  have k4 := (hF 𝕜 n Φ').1 true
  rw [e'] at k4
  have hW' := ((hB 𝕜 n).2.2.2 _ _ _ h0 hW).1
  have hV' := ((hB 𝕜 n).2.2.2 _ _ _ h0' hV).1
  set D : ℂ := ((dk 𝕜 : ℂ) ^ n)⁻¹
  set χ := C.ch i (u + s) with hχ
  set τ : G 𝕜 n → G 𝕜 n := fun t => SymplecticTransfer.Jn n 𝕜 * tr t
  have cτ : Continuous τ := continuous_const.mul tr_c
  have a1 : ∀ x, x ≠ 0 → χ x = C.ch i u x * ab x s := fun x hx => by
    rw [hχ, C.sh _ _ _ hx, C.sh i u _ hx, ab_add hx, mul_assoc]
  have a2 : ∀ x, x ≠ 0 → ‖χ x‖ = ‖x‖ ^ (dk 𝕜 * (u + s).re) := fun x hx => by
    rw [hχ, C.sh _ _ _ hx, norm_mul, C.nm _ _ hx, one_mul, ab_nrm hx]
  have a3 : ∀ x, x ≠ 0 → (χ x)⁻¹ * ab x 1 = (C.ch i u x)⁻¹ * ab x (1 - s) := fun x hx => by
    have := ab_add hx (1 - s) s
    rw [sub_add_cancel] at this
    rw [a1 x hx, this, mul_inv]; field_simp [ab_ne hx s]
  have a4 : ∀ x, x ≠ 0 → ‖(χ x)⁻¹ * ab x 1‖ = ‖x‖ ^ (dk 𝕜 * (1 - (u + s).re)) := fun x hx => by
    rw [norm_mul, norm_inv, a2 x hx, ab_nrm hx, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.2 hx)]
    congr 1; simp; ring
  have m4 : Measurable fun x => (χ x)⁻¹ * ab x 1 := (C.ms _ _).inv.mul (measurable_absPow _)
  have r1 : α' < (u + s).re := by simp; linarith
  have r2 : α' < 1 - (u + s).re := by simp; linarith
  have r3 : α + α' < (1 - s).re := by simp; linarith
  have q := C.qc i u
  have A1 := zetaIntegral_godement_eq_double_integral (b := true) hw hI h0 h0' hW hV (k1 false) (C.ms _ _) q.one q.mul a1 a2 hs r1
  have A2 := zetaIntegral_godement_eq_double_integral (b := false) (χ := fun x => (C.ch i u x)⁻¹) hw hI h0 h0' hW' hV' k4 m4 (by simp [q.one])
    (fun x y hx hy => by rw [q.mul x y hx hy, mul_inv]) a3 a4 r3 r2
  rw [Bool.not_false, ← integral_integral_swap (integrable_doubleZetaIntegrand hw hI h0 h0' hW' hV' continuous_id (fun _ _ => rfl) k4 m4 a4 r3 r2)] at A2
  have B1 : c₁ * AdjacentRankRankinSelbergIntegral s (God true (C.ch i u) W Φ) w =
      D * ∫ t, ∫ x, DoubleZetaIntegrand (contragredientWhittaker W) w τ (fun x η => Φ (snc x η)) (1 - s) χ t x ∂μG 𝕜 n ∂νS 𝕜 n := by
    rw [integral_integral_swap (integrable_doubleZetaIntegrand hw hI h0 h0' hW' hV cτ (fun β t => (hB 𝕜 n).1 β 0 t) k2 (C.ms _ _) a2 r3 r1),
      A1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨Θ, t1, t2⟩ := k3 (mv x)
    have := h1 x Θ
    rw [t2] at this
    simp only [EqualRankRankinSelbergIntegral, t1] at this
    simp only [DoubleZetaIntegrand, integral_mul_const, ← mul_assoc]
    congr 2
    refine Eq.trans this.symm ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [contragredientWhittaker, SymplecticTransfer.rt, τ]; ring
  have B2 : AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (God true (C.ch i u) W Φ)) (contragredientWhittaker w) = C.ch i 0 ((-1) ^ n) *
      AdjacentRankRankinSelbergIntegral (1 - s) (God false (fun x => (C.ch i u x)⁻¹) (contragredientWhittaker W) (fun ξ => matrixFourierTransform true Φ (-ξ))) (contragredientWhittaker w) := by
    rw [hD 𝕜 C n true α i u W Φ hu hW]
    simp only [AdjacentRankRankinSelbergIntegral, mul_assoc, integral_const_mul]; rfl
  rw [B2, A2, show σ * c₁ * c₂ * AdjacentRankRankinSelbergIntegral s (God true (C.ch i u) W Φ) w = σ * c₂ * (c₁ * AdjacentRankRankinSelbergIntegral s (God true (C.ch i u) W Φ) w) by ring,
    B1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  obtain ⟨Θ, t1, t2⟩ := k5 (lr t)
  have f := h2 (τ t) Θ
  have f1 : ∫ x, DoubleZetaIntegrand (contragredientWhittaker W) w τ (fun x η => Φ (snc x η)) (1 - s) χ t x ∂μG 𝕜 n = contragredientWhittaker W t * ab (dt t) (1 - s) *
      ∫ x, Θ x.val * w (τ t * x) * (χ (dt x) * ab (dt x) ((n - 1) / 2)) ∂μG 𝕜 n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [DoubleZetaIntegrand, ← t1]
    show _ = _ * (Θ (mv x) * _ * _)
    ring
  simp only [f1]
  rw [show ∀ a b : ℂ, σ * c₂ * (D * (a * b)) = σ * D * a * (c₂ * b) from fun a b => by ring, ← f,
    ← integral_mul_left_eq_self _ (-1 : G 𝕜 n), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have n1 : ((-1 : 𝕜) ^ n) ≠ 0 := by simp
  have n2 : ‖(-1 : 𝕜) ^ n‖ = 1 := by simp
  have n3 : ∀ c, ab ((-1 : 𝕜) ^ n) c = 1 := fun c => by simp [ab]
  have n4 : C.ch i 0 ((-1) ^ n) ≠ 0 := fun h => by simpa [h] using C.nm i _ n1
  have n5 : dt (-x) = (-1) ^ n * dt x := by simp [dt, det_neg]
  have n6 : χ (dt (-x)) = C.ch i 0 ((-1) ^ n) * χ (dt x) := by
    rw [n5, hχ, (C.qc _ _).mul _ _ n1 (glDet_ne_zero x), C.sh _ _ _ n1, n3, mul_one]
  have n7 : contragredientWhittaker w (t * -x) = σ * w (τ t * tr x) := by
    rw [contragredientWhittaker, tr_mul, tr_neg, mul_neg, mul_neg, hσ, mul_assoc]
  have n8 : -mv (-x) = mv x := by funext a b; simp [mv]
  have n9 : ab (dt x) ((n + 1) / 2) = ab (dt x) 1 * ab (dt x) ((n - 1) / 2) := by
    rw [← ab_add (glDet_ne_zero _)]; congr 1; ring
  simp only [DoubleZetaIntegrand, neg_one_mul, id, t2, n6, n7, n8, n9]
  simp only [n5, ab_mul, n3, one_mul, mul_inv]
  show _ = _ * (matrixFourierTransform true Θ (mv x) * _ * _)
  field_simp
theorem stA_of (hF : SchwartzFourierProperties) (hw : IwasawaMeasureFormula) (hB : WhB) (hI : GaugeIntegrability₂) (hT : GodementTranslationProperty) (hD : Dual) : StA := by
  intro 𝕜 _ C n α α' i u s c₁ c₂ σ W w Φ hu h0 hs hs' hW hV hσ h1 h2 g
  obtain ⟨Φ', e⟩ := (hT 𝕜 C n true i u W Φ).1 g
  rw [e]
  refine core hF hw hB hI hD C i Φ' hu h0 hs hs' hW hV ?_ h1 h2
  split_ifs with h
  · subst h
    intro g
    rw [one_mul, show -g = g from Units.ext (Subsingleton.elim _ _)]
  · exact hσ
end ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.ArchimedeanLocalAssembly
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem glDet_ne_zero₂ (g : G 𝕜 n) : dt g ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem determinant_mul_eq (g h : G 𝕜 n) : dt (g * h) = dt g * dt h := by
  simp [dt, Matrix.det_mul]

theorem glDet_invTranspose (h : G 𝕜 n) : dt (tr h) = (dt h)⁻¹ := by
  have e : dt h * (h⁻¹).val.det = 1 := by
    rw [dt, ← Matrix.det_mul, ← Units.val_mul]; simp
  have hne := glDet_ne_zero₂ h
  show ((h⁻¹).valᵀ).det = _
  rw [Matrix.det_transpose]
  exact mul_left_cancel₀ hne (by rw [e, mul_inv_cancel₀ hne])

theorem norm_det_J_eq_one : ‖dt (SymplecticTransfer.Jn n 𝕜)‖ = 1 := by
  have h : dt (SymplecticTransfer.Jn n 𝕜) * dt (SymplecticTransfer.Jn n 𝕜) = 1 := by
    rw [← determinant_mul_eq, SymplecticTransfer.Jn_mul_self_eq_one]; simp [dt]
  have h2 : ‖dt (SymplecticTransfer.Jn n 𝕜)‖ * ‖dt (SymplecticTransfer.Jn n 𝕜)‖ = 1 := by rw [← norm_mul, h, norm_one]
  refine (mul_self_eq_one_iff.1 h2).resolve_right fun e => ?_
  linarith [norm_nonneg (dt (SymplecticTransfer.Jn n 𝕜))]

theorem ab_one (s : ℂ) : ab (1 : 𝕜) s = 1 := by simp [ab]

theorem ab_add {x : 𝕜} (hx : x ≠ 0) (a b : ℂ) : ab x (a + b) = ab x a * ab x b := by
  have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  unfold ab; rw [mul_add, Complex.cpow_add _ _ h]

theorem ab_mul (x y : 𝕜) (s : ℂ) : ab (x * y) s = ab x s * ab y s := by
  unfold ab
  rw [norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem absPow_det_antidiagonal_mul_invTranspose (h : G 𝕜 n) (c : ℂ) : ab (dt (SymplecticTransfer.Jn n 𝕜 * tr h)) c = ab (dt h) (-c) := by
  unfold ab
  rw [determinant_mul_eq, norm_mul, norm_det_J_eq_one, one_mul, glDet_invTranspose, norm_inv, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_ne_zero.symm),
    mul_neg, Complex.cpow_neg]

def tw (c : ℂ) (W : G 𝕜 n → ℂ) : G 𝕜 n → ℂ := fun h => W h * ab (dt h) c

theorem rightTranslate_detTwist (g : G 𝕜 n) (c : ℂ) (W : G 𝕜 n → ℂ) :
    SymplecticTransfer.rt g (tw c W) = fun h => ab (dt g) c * tw c (SymplecticTransfer.rt g W) h := by
  funext h; simp only [SymplecticTransfer.rt, tw, determinant_mul_eq, ab_mul]; ring

theorem contragredientWhittaker_detTwist (c : ℂ) (W : G 𝕜 n → ℂ) : contragredientWhittaker (tw c W) = tw (-c) (contragredientWhittaker W) := by
  funext h; simp only [contragredientWhittaker, tw, absPow_det_antidiagonal_mul_invTranspose]

theorem zetaIntegral_const_mul_left (s a : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) :
    AdjacentRankRankinSelbergIntegral s (fun h => a * W h) w = a * AdjacentRankRankinSelbergIntegral s W w := by
  simp only [AdjacentRankRankinSelbergIntegral, mul_assoc]; rw [integral_const_mul]

theorem zetaIntegral_detTwist (s c c' : ℂ) (W : G 𝕜 (n + 1) → ℂ) (w : G 𝕜 n → ℂ) :
    AdjacentRankRankinSelbergIntegral s (tw c W) (tw c' w) = AdjacentRankRankinSelbergIntegral (s + c + c') W w := by
  unfold AdjacentRankRankinSelbergIntegral
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have e : dt (em h) = dt h := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
  simp only [tw, e]
  rw [show s + c + c' - 1 / 2 = c + c' + (s - 1 / 2) by ring, ab_add (glDet_ne_zero₂ h), ab_add (glDet_ne_zero₂ h)]
  ring

theorem FA_tw_tw_of_FA_add {s c c' K : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ}
    (h : AdjacentRankFunctionalEquation (s + c + c') K W w) : AdjacentRankFunctionalEquation s K (tw c W) (tw c' w) := by
  intro g
  have h1 := h g
  have e1 := rightTranslate_detTwist g c W
  have e2 : contragredientWhittaker (SymplecticTransfer.rt g (tw c W)) = fun h => ab (dt g) c * tw (-c) (contragredientWhittaker (SymplecticTransfer.rt g W)) h := by
    rw [e1, ← contragredientWhittaker_detTwist]; rfl
  rw [e2, e1, zetaIntegral_const_mul_left, zetaIntegral_const_mul_left, contragredientWhittaker_detTwist, zetaIntegral_detTwist, zetaIntegral_detTwist,
    show 1 - s + -c + -c' = 1 - (s + c + c') by ring, h1]
  ring

theorem sub0 : Subsingleton (G 𝕜 0) :=
  ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

theorem dt0 (h : G 𝕜 0) : dt h = 1 := by simp [dt]

theorem adjacentRankFunctionalEquation_zero (s : ℂ) (W : G 𝕜 1 → ℂ) : AdjacentRankFunctionalEquation s 1 W (fun _ : G 𝕜 0 => 1) := by
  intro g
  have hem : ∀ h : G 𝕜 0, em h = 1 := fun h => by
    rw [sub0.elim h 1]; exact map_one _
  have hJ : SymplecticTransfer.Jn 1 𝕜 = 1 := Units.ext (Matrix.ext fun a b => by
    rw [SymplecticTransfer.Jn_val, Subsingleton.elim b a]; simp [Subsingleton.elim a.rev a])
  have ht : tr (1 : G 𝕜 1) = 1 := Units.ext (by simp [tr])
  simp only [AdjacentRankRankinSelbergIntegral]
  rw [one_mul]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp [contragredientWhittaker, SymplecticTransfer.rt, hem, hJ, ht, dt0, ab_one]

section
variable (C : CF 𝕜)

theorem gt_tw (hT : GodementTranslationProperty) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    GodementTower C b Φ i (fun a => μ a + c) n = tw c (GodementTower C b Φ i μ n) := by
  induction n with
  | zero => funext g; simp [GodementTower, tw, dt0, ab_one]
  | succ n ih =>
    show God b (C.ch (i n) (μ n + c)) (GodementTower C b Φ i (fun a => μ a + c) n) (Φ n) = _
    rw [ih]
    exact (hT 𝕜 C n b (i n) (μ n) (GodementTower C b Φ i μ n) (Φ n)).2.1 c

theorem whittakerWithSharpGauge_godementTower (hK : GodementStepPreservesGauge) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (α : ℝ) (n : ℕ)
    (h : ∀ a < n, |(μ a).re| ≤ α) : WhittakerWithSharpGauge b α (GodementTower C b Φ i μ n) := by
  induction n with
  | zero =>
    have : IsEmpty (NP 0) := ⟨fun p => p.1.1.elim0⟩
    refine ⟨continuous_const, fun u _ g => ?_, fun ε _ N => ⟨1, fun g => ?_⟩⟩
    · simp [GodementTower, SymplecticTransfer.supA, ps]
    · simp [GodementTower, gg]
  | succ n ih =>
    exact hK 𝕜 C n b α (i n) (μ n) _ (Φ n) (h n (by omega)) (ih fun a ha => h a (by omega))

theorem sg_prod_ch_neg_one_GT (hT : GodementTranslationProperty) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ) :
    Sg (∏ a ∈ Finset.range n, C.ch (i a) 0 (-1)) (GodementTower C b Φ i μ n) := by
  induction n with
  | zero => intro g; simp [GodementTower]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hT 𝕜 C n b (i n) (μ n) (GodementTower C b Φ i μ n) (Φ n)).2.2 _ ih

theorem fg_GT (hGJ : GodementEqJacquetIntegral) (hJ : GodementJacquetForJacquetIntegrals) (b : Bool) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ)
    (j : C.I) (s : ℂ) (hμ : Sh μ n) (hs : ∀ a < n, 0 < (μ a + s).re ∧ (μ a + s).re < 1) :
    GodementJacquetEquation (C.ch j s) (∏ a ∈ Finset.range n, C.gam (i a + j) (μ a + s)) (GodementTower C b Φ i μ n) := by
  obtain ⟨h1, h2⟩ := hGJ 𝕜 C b Φ i μ n hμ
  have h3 := hJ 𝕜 C n b (fun a : Fin n => i a) (fun a => μ a) j s _ (fun a => hs a a.2)
    (fun a c hac => (hμ a c hac c.2).1) h1
  rw [h2, Finset.prod_range fun a => C.gam (i a + j) (μ a + s)]
  exact h3

def cS (i' : ℕ → C.I) (n : ℕ) : ℂ := ∏ b ∈ Finset.range n, C.ch (i' b) 0 (-1)
def cG (i : ℕ → C.I) (μ : ℕ → ℂ) (i' : ℕ → C.I) (μ' : ℕ → ℂ) (s : ℂ) (p q : ℕ) : ℂ :=
  ∏ a ∈ Finset.range p, ∏ b ∈ Finset.range q, C.gam (i a + i' b) (s + μ a + μ' b)

theorem cG_succ (i : ℕ → C.I) (μ : ℕ → ℂ) (i' : ℕ → C.I) (μ' : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    cG C i μ i' μ' s (n + 1 + 1) (n + 1) = cG C i μ i' μ' s (n + 1) n *
      (∏ a ∈ Finset.range (n + 1), C.gam (i a + i' n) (μ a + (μ' n + s))) *
      ∏ b ∈ Finset.range (n + 1), C.gam (i' b + i (n + 1)) (μ' b + (μ (n + 1) + s)) := by
  have hin : ∏ a ∈ Finset.range (n + 1), ∏ b ∈ Finset.range (n + 1), C.gam (i a + i' b) (s + μ a + μ' b) =
      (∏ a ∈ Finset.range (n + 1), ∏ b ∈ Finset.range n, C.gam (i a + i' b) (s + μ a + μ' b)) *
        ∏ a ∈ Finset.range (n + 1), C.gam (i a + i' n) (s + μ a + μ' n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_range_succ _ _
  simp only [cG]
  rw [Finset.prod_range_succ _ (n + 1), hin]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun a _ => by congr 1; ring
  · exact Finset.prod_congr rfl fun b _ => by rw [add_comm (i' b)]; congr 1; ring

theorem stepP (hK : GodementStepPreservesGauge) (hT : GodementTranslationProperty) (hA : StA) (hB : EqualRankFromAdjacentRank) (hJ : GodementJacquetForJacquetIntegrals) (hGJ : GodementEqJacquetIntegral)
    (Φ Φ' : Tw 𝕜) (i i' : ℕ → C.I) (μ μ' : ℕ → ℂ) (s : ℂ) (α α' : ℝ) (h0 : 0 ≤ α) (h0' : 0 ≤ α')
    (h1 : α + α' < s.re) (h2 : s.re < 1 - α - α') (n : ℕ) :
    Sh μ (n + 1) → Sh μ' n → (∀ a < n + 1, |(μ a).re| ≤ α) → (∀ b < n, |(μ' b).re| ≤ α') →
    AdjacentRankFunctionalEquation s (cS C i' n ^ n * cG C i μ i' μ' s (n + 1) n) (GodementTower C true Φ i μ (n + 1)) (GodementTower C false Φ' i' μ' n) := by
  induction n with
  | zero =>
    intro _ _ _ _
    rw [show cS C i' 0 ^ 0 * cG C i μ i' μ' s (0 + 1) 0 = 1 by simp [cS, cG]]
    exact adjacentRankFunctionalEquation_zero s _
  | succ n ih =>
    intro hμ hμ' hb hb'
    have FAn := ih (fun a c hac hc => hμ a c hac (by omega)) (fun a c hac hc => hμ' a c hac (by omega))
      (fun a ha => hb a (by omega)) (fun a ha => hb' a (by omega))
    have W1 := whittakerWithSharpGauge_godementTower C hK true Φ i μ α (n + 1) fun a ha => hb a (by omega)
    have W2 := whittakerWithSharpGauge_godementTower C hK false Φ' i' μ' α' n fun a ha => hb' a (by omega)
    have W3 := whittakerWithSharpGauge_godementTower C hK false Φ' i' μ' α' (n + 1) hb'
    have F1 := fg_GT C hGJ hJ true Φ i μ (n + 1) (i' n) (μ' n + s)
      (fun a c hac hc => hμ a c hac (by omega)) fun a ha => by
        have e1 := abs_le.1 (hb a (by omega))
        have e2 := abs_le.1 (hb' n (by omega))
        simp only [Complex.add_re]; constructor <;> linarith
    have B := hB 𝕜 C n α α' (i' n) (μ' n) s _ _ (GodementTower C true Φ i μ (n + 1)) (GodementTower C false Φ' i' μ' n) (Φ' n)
      (hb' n (by omega)) h0 h1 h2 W1 W2 FAn F1
    have F2 := fg_GT C hGJ hJ false Φ' i' μ' (n + 1) (i (n + 1)) (μ (n + 1) + s) hμ' fun b hb2 => by
        have e1 := abs_le.1 (hb (n + 1) (by omega))
        have e2 := abs_le.1 (hb' b (by omega))
        simp only [Complex.add_re]; constructor <;> linarith
    have S : Sg (cS C i' (n + 1)) (GodementTower C false Φ' i' μ' (n + 1)) := sg_prod_ch_neg_one_GT C hT false Φ' i' μ' (n + 1)
    have A := hA 𝕜 C (n + 1) α α' (i (n + 1)) (μ (n + 1)) s _ _ _ (GodementTower C true Φ i μ (n + 1))
      (GodementTower C false Φ' i' μ' (n + 1)) (Φ (n + 1)) (hb (n + 1) (by omega)) h0' h1 h2 W1 W3 S B F2
    rw [if_neg (Nat.succ_ne_zero n)] at A
    have hS : cS C i' (n + 1) = cS C i' n * C.ch (i' n) 0 (-1) := Finset.prod_range_succ _ _
    convert A using 1
    · rw [cG_succ, hS]
      ring
    · rfl

end

theorem sh_rng {μ : ℕ → ℂ} {t a : ℕ} (h : Sh μ (t + 1)) (ha : a < t + 1) :
    (μ 0).re ≤ (μ a).re ∧ (μ a).re ≤ (μ t).re := by
  constructor
  · rcases Nat.eq_zero_or_pos a with rfl | h0
    · exact le_rfl
    · exact (h 0 a h0 ha).1.le
  · rcases Nat.lt_or_ge a t with h0 | h0
    · exact (h a t h0 (by omega)).1.le
    · rw [show a = t by omega]

theorem sh_add {μ : ℕ → ℂ} {t : ℕ} (c : ℂ) (h : Sh μ t) : Sh (fun a => μ a + c) t := by
  intro a b hab hb
  have := h a b hab hb
  simp only [Complex.add_re]; constructor <;> linarith [this.1, this.2]

theorem asmL : LocalFunctionalEquationImplication := by
  intro hK hT hA hB hJ hGJ 𝕜 _ C n Φ i μ Φ' i' μ' s hμ hμ' hs
  cases n with
  | zero =>
    rw [show (∏ b ∈ Finset.range 0, C.ch (i' b) 0 (-1)) ^ 0 * ∏ a ∈ Finset.range (0 + 1),
      ∏ b ∈ Finset.range 0, C.gam (i a + i' b) (s + μ a + μ' b) = 1 by simp]
    exact adjacentRankFunctionalEquation_zero s _
  | succ m =>
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((μ 0).re + (μ (m + 1)).re) / 2 : ℝ) := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c : ℂ, c = (((μ' 0).re + (μ' m).re) / 2 : ℝ) := ⟨_, rfl⟩
    have hcr : c.re = ((μ 0).re + (μ (m + 1)).re) / 2 := by rw [hc]; exact Complex.ofReal_re _
    have hcr' : c'.re = ((μ' 0).re + (μ' m).re) / 2 := by rw [hc']; exact Complex.ofReal_re _
    have r0 := sh_rng (t := m + 1) hμ (a := m + 1) (by omega)
    have r0' := sh_rng (t := m) hμ' (a := m) (by omega)
    have s1 := hs 0 (by omega) 0 (by omega)
    have s2 := hs (m + 1) (by omega) m (by omega)
    simp only [Complex.add_re] at s1 s2
    have key := stepP C hK hT hA hB hJ hGJ Φ Φ' i i' (fun a => μ a + -c) (fun a => μ' a + -c')
      (s + c + c') (((μ (m + 1)).re - (μ 0).re) / 2) (((μ' m).re - (μ' 0).re) / 2)
      (by linarith [r0.1]) (by linarith [r0'.1])
      (by simp only [Complex.add_re]; linarith) (by simp only [Complex.add_re]; linarith) (m + 1)
      (sh_add _ hμ) (sh_add _ hμ')
      (fun a ha => by
        have := sh_rng (t := m + 1) hμ ha
        simp only [Complex.add_re, Complex.neg_re]
        rw [abs_le]; constructor <;> linarith [this.1, this.2])
      (fun a ha => by
        have := sh_rng (t := m) hμ' ha
        simp only [Complex.add_re, Complex.neg_re]
        rw [abs_le]; constructor <;> linarith [this.1, this.2])
    have t := FA_tw_tw_of_FA_add key
    have e1 : tw c (GodementTower C true Φ i (fun a => μ a + -c) (m + 1 + 1)) = GodementTower C true Φ i μ (m + 1 + 1) := by
      rw [← gt_tw C hT]; congr 1; funext a; simp
    have e2 : tw c' (GodementTower C false Φ' i' (fun a => μ' a + -c') (m + 1)) = GodementTower C false Φ' i' μ' (m + 1) := by
      rw [← gt_tw C hT]; congr 1; funext a; simp
    rw [e1, e2] at t
    have e3 : cG C i (fun a => μ a + -c) i' (fun a => μ' a + -c') (s + c + c') (m + 1 + 1) (m + 1) =
        cG C i μ i' μ' s (m + 1 + 1) (m + 1) :=
      Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => by congr 1; ring
    rw [e3] at t
    exact t

end ArchimedeanWhittakerTheory.GodementSections.ArchimedeanLocalAssembly
end
end
section
open MeasureTheory Set
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus

lemma gaugeTorusIntegrand_eq {n : ℕ} (β ν : ℝ) (M : ℕ) (s : Fin (n + 1) → ℝ) (t : Fin n → ℝ) :
    ArchimedeanWhittakerTheory.GaugeTorusIntegral.tI β ν M s t = Real.exp (-ν * ∑ j, s j) * (wt β ν s t * ker M s t) := by
  unfold ArchimedeanWhittakerTheory.GaugeTorusIntegral.tI wt ker ph
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem gauge_torus_integral : ArchimedeanWhittakerTheory.GaugeTorusIntegral.TorusIntegralBound₂ := by
  intro n β ν ε N hν hε
  obtain ⟨M, C, hC, h⟩ := gauge (n := n) β ν ε hν hε N (ι := ArchimedeanWhittakerTheory.GodementSections.NP (n + 1)) Subtype.val (fun p => p.2)
  refine ⟨M, C, fun s => ?_⟩
  obtain ⟨h1, h2⟩ := h M le_rfl s
  have e : ArchimedeanWhittakerTheory.GaugeTorusIntegral.tI β ν M s = fun t => Real.exp (-ν * ∑ j, s j) * (wt β ν s t * ker M s t) :=
    funext (gaugeTorusIntegrand_eq β ν M s)
  rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have e2 : ∏ j, Real.exp ((β + ε) * |s j| - ν * s j) =
      Real.exp (-ν * ∑ j, s j) * Real.exp ((β + ε) * ∑ j, |s j|) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-ν * ∑ j, s j)).le
  refine this.trans (le_of_eq ?_)
  unfold ph
  ring

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
