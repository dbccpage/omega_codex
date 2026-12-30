import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.TensorBasis
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements Filter Topology
namespace ArtinGaloisProofs.A6Kern

lemma layer_cake {ι : Type} [Fintype ι] (D' : ℕ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    IntegrableOn (fun y : ℝ => (D' : ℝ) * ((Finset.univ.filter fun i => y ≤ r i).card : ℝ)) (Set.Ioc 0 1) ∧
    ∫ y in Set.Ioc (0 : ℝ) 1, (D' : ℝ) * ((Finset.univ.filter fun i => y ≤ r i).card : ℝ) ≤ D' * ∑ i, r i := by
  have heq : (fun y : ℝ => (D' : ℝ) * ((Finset.univ.filter fun i => y ≤ r i).card : ℝ)) =
      fun y => ∑ i, (D' : ℝ) * (Set.Iic (r i)).indicator (fun _ => (1 : ℝ)) y := by
    funext y; rw [Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  have hint : ∀ i, IntegrableOn (fun y => (D' : ℝ) * (Set.Iic (r i)).indicator (fun _ => (1 : ℝ)) y) (Set.Ioc 0 1) := by
    intro i
    exact ((integrableOn_const (C := (1:ℝ)) (by simp)).indicator measurableSet_Iic).const_mul _
  rw [heq]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  calc volume.real (Set.Ioc (0:ℝ) 1 ∩ Set.Iic (r i)) ≤ volume.real (Set.Ioc 0 (r i)) :=
        measureReal_mono (fun y hy => ⟨hy.1.1, hy.2⟩) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    _ = r i := by rw [Real.volume_real_Ioc_of_le (hr i), sub_zero]

lemma tail (M : ℕ) (ς : ℝ) (hς : 0 < ς) (η : ℝ) (hη : 0 < η) :
    ∃ L : ℕ, ∀ L₂ : ℕ, ∑ k ∈ Finset.Ico (L + 1) (L₂ + 1), (M : ℝ) * (1 + k) ^ M * (2 : ℝ) ^ (-(k : ℝ) * ς) ≤ η := by
  set φ : ℕ → ℝ := fun k => (M : ℝ) * (1 + k) ^ M * (2 : ℝ) ^ (-(k : ℝ) * ς) with hφ
  have hφ0 : ∀ k, 0 ≤ φ k := fun k => by positivity
  set r : ℝ := (2 : ℝ) ^ (-ς) with hr
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * ς) = r ^ k := by
    intro k; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hsum : Summable φ := by
    have hr1' : r < 1 := by simpa [Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < r by positivity)] using hr1
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one M hr1).add (summable_geometric_of_lt_one (r := r) (by positivity) hr1')
    refine Summable.of_nonneg_of_le hφ0 (fun k => ?_) (h1.mul_left ((M : ℝ) * 2 ^ M))
    simp only [hφ, hpow]
    have hk : ((1 : ℝ) + k) ^ M ≤ 2 ^ M * ((k : ℝ) ^ M + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, add_zero, one_pow]
        have h2 : (1:ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
        have h0 : (0:ℝ) ≤ (0:ℝ) ^ M := by positivity
        nlinarith
      · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
        have : (1 : ℝ) + k ≤ 2 * k := by linarith
        calc ((1 : ℝ) + k) ^ M ≤ (2 * k) ^ M := pow_le_pow_left₀ (by positivity) this M
          _ = 2 ^ M * k ^ M := mul_pow _ _ _
          _ ≤ 2 ^ M * ((k : ℝ) ^ M + 1) := by nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) M]
    have hrk : 0 ≤ r ^ k := by positivity
    calc (M : ℝ) * (1 + k) ^ M * r ^ k ≤ (M : ℝ) * (2 ^ M * ((k : ℝ) ^ M + 1)) * r ^ k := by gcongr
      _ = (M : ℝ) * 2 ^ M * ((k : ℝ) ^ M * r ^ k + r ^ k) := by ring
  have ht := tendsto_sum_nat_add φ
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨N, fun L₂ => ?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  have hs' : Summable fun k => φ (k + (N + 1)) := (summable_nat_add_iff (N + 1)).mpr hsum
  calc ∑ k ∈ Finset.range (L₂ + 1 - (N + 1)), φ (N + 1 + k) = ∑ k ∈ Finset.range (L₂ + 1 - (N + 1)), φ (k + (N + 1)) :=
        Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∑' k, φ (k + (N + 1)) := hs'.sum_le_tsum _ (fun k _ => hφ0 _)
    _ ≤ η := (hN (N + 1) (by omega)).le

lemma rpow_q_le (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (ς : ℝ) (hς : 0 < ς) :
    (q : ℝ) ^ (-(k : ℝ) * ς) ≤ (2 : ℝ) ^ (-(k : ℝ) * ς) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [show -(k : ℝ) * ς = -((k : ℝ) * ς) by ring, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq' (by positivity))

section sr
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] {E : ℕ → Submodule ℂ (G → ℂ)}
  {L d L₂ d₂ : ℕ} {e : Fin d → G → ℂ} {j : Fin d → ℕ} {ε : Fin d₂ → G → ℂ} {ι : Fin d₂ → ℕ}

lemma sum_fib (hgb : IsGradedOrthonormalBasis μ E L d e j) (f : ℕ → ℝ) :
    ∑ a, f (j a) = ∑ k ∈ Finset.range (L + 1), ((Finset.univ.filter (j · = k)).card : ℝ) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := j) (t := Finset.range (L + 1))
    (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hgb.deg a).1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const, nsmul_eq_mul]

lemma sum_rpow_le_add_tail (hgb : IsGradedOrthonormalBasis μ E L d e j) (hgb₂ : IsGradedOrthonormalBasis μ E L₂ d₂ ε ι) (hLL : L ≤ L₂) (q : ℕ) (hq : 2 ≤ q) (M : ℕ)
    (hdim : ∀ k, Module.Finite ℂ (E k) ∧ Module.finrank ℂ (E k) ≤ M * (1 + k) ^ M) (ς : ℝ) (hς : 0 < ς) :
    ∑ b, (q : ℝ) ^ (-(ι b : ℝ) * ς) ≤ ∑ a, (q : ℝ) ^ (-(j a : ℝ) * ς) +
      ∑ k ∈ Finset.Ico (L + 1) (L₂ + 1), (M : ℝ) * (1 + k) ^ M * (2 : ℝ) ^ (-(k : ℝ) * ς) := by
  rw [sum_fib hgb₂ (fun k => (q : ℝ) ^ (-(k : ℝ) * ς)), sum_fib hgb (fun k => (q : ℝ) ^ (-(k : ℝ) * ς)),
    ← Finset.sum_range_add_sum_Ico _ (by omega : L + 1 ≤ L₂ + 1)]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (Finset.sum_le_sum fun k hk => ?_)
  · have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hgb₂.fib_eq hgb (by omega) hk']
  · have hk' := Finset.mem_Ico.mp hk
    have h1 : ((Finset.univ.filter (ι · = k)).card : ℝ) ≤ M * (1 + k) ^ M := by
      have := (hgb₂.fib_le (by omega : k ≤ L₂)).trans (hdim k).2
      exact_mod_cast this
    have h2 := rpow_q_le q hq k ς hς
    calc ((Finset.univ.filter (ι · = k)).card : ℝ) * (q : ℝ) ^ (-(k : ℝ) * ς)
        ≤ (M * (1 + k) ^ M) * (2 : ℝ) ^ (-(k : ℝ) * ς) := by gcongr
      _ = _ := by ring
end sr

lemma lam_bound (K₁ : ℝ) (hK₁ : 1 ≤ K₁) (ς : ℝ) (hς : 0 < ς) (N₀ : ℕ) (hN₀ : K₁ ^ (12 / ς) ≤ N₀) (qv : ℕ) (hq : 2 ≤ qv)
    (S : ℝ) (hS : 1 ≤ S) (m : ℕ) :
    (if m = 0 then S else K₁ * (qv : ℝ) ^ (-(m : ℝ) * ς / 3)) ≤
      S * (if qv ≤ N₀ then K₁ else 1) * ((qv : ℝ) ^ m) ^ (-ς / 4) := by
  have hq' : (2 : ℝ) ≤ qv := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < qv := by linarith
  have hf1 : (1 : ℝ) ≤ if qv ≤ N₀ then K₁ else 1 := by by_cases h : qv ≤ N₀ <;> simp [h, hK₁]
  have hpow : ((qv : ℝ) ^ m) ^ (-ς / 4) = (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; ring_nf
  rw [hpow]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true, Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.rpow_zero, mul_one]
    nlinarith
  · rw [if_neg (by omega)]
    have hsplit : (qv : ℝ) ^ (-(m : ℝ) * ς / 3) = (qv : ℝ) ^ (-(m : ℝ) * ς / 4) * (qv : ℝ) ^ (-(m : ℝ) * ς / 12) := by
      rw [← Real.rpow_add hq0]; ring_nf
    have hkey : K₁ * (qv : ℝ) ^ (-(m : ℝ) * ς / 12) ≤ if qv ≤ N₀ then K₁ else 1 := by
      split_ifs with hle
      · have : (qv : ℝ) ^ (-(m : ℝ) * ς / 12) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
            have hm0 : (0:ℝ) ≤ m := by positivity
            nlinarith)
        nlinarith
      · push Not at hle
        have hN : K₁ ^ (12 / ς) < qv := lt_of_le_of_lt hN₀ (by exact_mod_cast hle)
        have h1 : K₁ ≤ (qv : ℝ) ^ (ς / 12) := by
          have := Real.rpow_le_rpow (by positivity) hN.le (show 0 ≤ ς / 12 by positivity)
          rwa [← Real.rpow_mul (by linarith), show 12 / ς * (ς / 12) = 1 by field_simp, Real.rpow_one] at this
        have h2 : (qv : ℝ) ^ (ς / 12) ≤ (qv : ℝ) ^ ((m : ℝ) * ς / 12) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have : (1:ℝ) ≤ m := by exact_mod_cast hm
            nlinarith)
        have h3 : (qv : ℝ) ^ (-(m : ℝ) * ς / 12) = ((qv : ℝ) ^ ((m : ℝ) * ς / 12))⁻¹ := by
          rw [← Real.rpow_neg hq0.le]; ring_nf
        rw [h3, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
    have hp4 : 0 ≤ (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by positivity
    rw [hsplit]
    calc K₁ * ((qv : ℝ) ^ (-(m : ℝ) * ς / 4) * (qv : ℝ) ^ (-(m : ℝ) * ς / 12))
        = (K₁ * (qv : ℝ) ^ (-(m : ℝ) * ς / 12)) * (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by ring
      _ ≤ (if qv ≤ N₀ then K₁ else 1) * (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by gcongr
      _ ≤ S * (if qv ≤ N₀ then K₁ else 1) * (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by
          have : 0 ≤ (if qv ≤ N₀ then K₁ else 1) * (qv : ℝ) ^ (-(m : ℝ) * ς / 4) := by positivity
          nlinarith

lemma prod_lam {V : Type} [Fintype V] (q : V → ℕ) (hq : ∀ v, 2 ≤ q v) (K₁ : ℝ) (hK₁ : 1 ≤ K₁) (ς : ℝ) (hς : 0 < ς)
    (N₀ n₀ : ℕ) (hN₀ : K₁ ^ (12 / ς) ≤ N₀) (hfew : (Finset.univ.filter fun v => q v ≤ N₀).card ≤ n₀)
    (S : V → ℝ) (hS : ∀ v, 1 ≤ S v) (m : V → ℕ) :
    ∏ v, (if m v = 0 then S v else K₁ * (q v : ℝ) ^ (-(m v : ℝ) * ς / 3)) ≤
      (∏ v, S v) * K₁ ^ n₀ * ((∏ v, q v ^ m v : ℕ) : ℝ) ^ (-ς / 4) := by
  have hnn : ∀ v, 0 ≤ (if m v = 0 then S v else K₁ * (q v : ℝ) ^ (-(m v : ℝ) * ς / 3)) := by
    intro v; split_ifs
    · linarith [hS v]
    · have := hq v; positivity
  refine (Finset.prod_le_prod₀ (fun v _ => hnn v) (fun v _ => lam_bound K₁ hK₁ ς hς N₀ hN₀ (q v) (hq v) (S v) (hS v) (m v))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hf : ∏ v, (if q v ≤ N₀ then K₁ else 1) ≤ K₁ ^ n₀ := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    exact pow_le_pow_right₀ hK₁ hfew
  have hl : ∏ v, ((q v : ℝ) ^ m v) ^ (-ς / 4) = ((∏ v, q v ^ m v : ℕ) : ℝ) ^ (-ς / 4) := by
    push_cast
    rw [Real.finset_prod_rpow _ _ (fun v _ => by positivity)]
  rw [hl]
  have h0 : 0 ≤ ∏ v, S v := Finset.prod_nonneg fun v _ => by linarith [hS v]
  have h1 : 0 ≤ ((∏ v, q v ^ m v : ℕ) : ℝ) ^ (-ς / 4) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf h0) h1

end ArtinGaloisProofs.A6Kern
