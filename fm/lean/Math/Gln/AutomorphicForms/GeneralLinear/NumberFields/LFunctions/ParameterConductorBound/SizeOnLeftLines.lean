import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.AnalyticConductorRatio

open Filter Complex RamanujanSelberg GeneralLinearForms.B.euler GeneralLinearForms.B.ratio GeneralLinearForms.SelbergMembership Finset
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.B.size

theorem norm_ig_eq_prod_mul_norm_ig_add_two_mul (μ : Multiset ℂ) (s : ℂ) (k : ℕ) : ‖ig μ s‖ = (μ.map fun m => ∏ j ∈ range k, ‖s + 2 * j + m‖ / (2 * Real.pi)).prod * ‖ig μ (s + 2 * k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ig_eq_prod_mul_ig_add_two, norm_mul, ratio.norm_prod, ← mul_assoc, ← Multiset.prod_map_mul]
    simp [prod_range_succ, mul_add, add_assoc, abs_of_pos Real.pi_pos, -prod_div_distrib]

theorem key {A : LFunctionData} {D : ℕ} (h : A.Ok D) (k : ℕ) {s : ℂ} (hs : s.re = 1 / 2 - k) :
    ‖A.L s‖ = ‖A.L (s + 2 * k)‖ * ((A.Q ^ 2) ^ k * (A.μ.map fun m => ∏ j ∈ range k, ‖s + 2 * j + m‖ / (2 * Real.pi)).prod) := by
  obtain ⟨η, h1, e⟩ := h.eqn
  have r : s + 2 * k = 1 - conj s := by apply Complex.ext <;> simp [hs]; ring
  have eΞ : ‖A.Ξ s‖ = ‖A.Ξ (s + 2 * k)‖ := by rw [e s, r]; simp [h1]
  have eP (τ : ℝ) : ‖(s + 2 * k - τ * I) * (s + 2 * k - 1 - τ * I)‖ = ‖(s - τ * I) * (s - 1 - τ * I)‖ := by
    rw [r, ← norm_conj]; congr 1; simp; ring
  have eQ : ‖(A.Q : ℂ) ^ (s + 2 * k)‖ = ‖(A.Q : ℂ) ^ s‖ * (A.Q ^ 2) ^ k := by
    rw [cpow_add _ _ (ofReal_ne_zero.2 h.QPositive.ne'), norm_mul, cpow_mul_nat]; simp
  have gen {a g y z q x : ℝ} (hq : q ≠ 0) : a * (y * g) / (z * x) = a * g / (z * q * x) * (q * y) := by field_simp
  rw [LFunctionData.L, LFunctionData.L, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, ratio.norm_prod, ratio.norm_prod, norm_ig_eq_prod_mul_norm_ig_add_two_mul _ s k, eΞ, eQ, funext eP]
  exact gen (pow_pos (pow_pos h.QPositive 2) k).ne'

theorem prod_le {μ : Multiset ℂ} {k : ℕ} {f g : ℂ → ℕ → ℝ} {c : ℝ} (h : ∀ m ∈ μ, ∀ j < k, 0 ≤ f m j ∧ f m j ≤ c * g m j) :
    (μ.map fun m => ∏ j ∈ range k, f m j).prod ≤ (c ^ k) ^ μ.card * (μ.map fun m => ∏ j ∈ range k, g m j).prod := by
  simpa [prod_mul_distrib] using Multiset.prod_map_le_prod_map₀ (s := μ) _ (fun m => ∏ j ∈ range k, c * g m j) (fun m hm => prod_nonneg fun j hj => (h m hm j (mem_range.1 hj)).1)
    fun m hm => prod_le_prod₀ (fun j hj => (h m hm j (mem_range.1 hj)).1) fun j hj => (h m hm j (mem_range.1 hj)).2

theorem far (μ : Multiset ℂ) (t : ℝ) : ∃ t', |t' - t| ≤ 1 ∧ ∀ m ∈ μ, 1 ≤ 2 * (μ.card + 1) * |t' + m.im| := by
  have p : (0 : ℝ) < μ.card + 1 := by positivity
  obtain ⟨i, hi, n⟩ := exists_mem_notMem_of_card_lt_card (s := (μ.map fun m => round (-(t + m.im) * (μ.card + 1))).toFinset) (t := Icc 0 μ.card)
    ((Multiset.toFinset_card_le _).trans_lt (by simp))
  obtain ⟨i0, i1⟩ : (0 : ℝ) ≤ i ∧ (i : ℝ) ≤ μ.card := by exact_mod_cast mem_Icc.1 hi
  refine ⟨t + i / (μ.card + 1), by rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_one p]; linarith, fun m hm => not_lt.1 fun l => n ?_⟩
  refine Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨m, hm, round_eq_iff.2 ?_⟩)
  have : |(t + m.im) * (μ.card + 1) + i| < 1 / 2 := by
    rw [show (t + m.im) * (μ.card + 1) + i = (μ.card + 1) * (t + i / (μ.card + 1) + m.im) by field_simp; ring, abs_mul, abs_of_pos p]; linarith
  constructor <;> linarith [abs_lt.1 this]

theorem near {k j : ℕ} (hj : j < k) {t t' : ℝ} (h : |t' - t| ≤ 1) (m : ℂ) : |‖(1 / 2 - k + t' * I + 2 * j + m : ℂ)‖ - ‖2 + t * I + m‖| ≤ k + 3 := by
  have : (j : ℝ) < k := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  refine (abs_norm_sub_norm_le ..).trans ((norm_le_abs_re_add_abs_im _).trans ?_)
  have : |2⁻¹ - (k : ℝ) + 2 * j - 2| ≤ k + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  simp
  linarith

end GeneralLinearForms.B.size
open GeneralLinearForms.B.size

theorem GeneralLinearForms.B.s_size : GeneralLinearForms.B.St_size := by
  rintro ⟨c, hc⟩ k D hk
  have π3 := Real.pi_gt_three
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have D0 : (0 : ℝ) ≤ D := D.cast_nonneg
  set b : ℝ := 1 + 2 * (D + 1) * (k + 3)
  have bk : k + 4 ≤ b := by nlinarith
  refine ⟨Real.exp (c * D) * ((b * (2 * Real.pi)) ^ k) ^ D, by positivity, fun A t h => ?_⟩
  obtain ⟨rfl, hμ⟩ := h.gamma
  have Q := h.QPositive
  have L (t : ℝ) := HasAbsLogNormLe.iff.2 (hc A _ (1 / 2 - k + t * I + 2 * k) h (by simp; linarith))
  have K (t : ℝ) := key h k (s := 1 / 2 - k + t * I) (by simp)
  have two (m) (hm : m ∈ A.μ) : 2 ≤ ‖2 + t * I + m‖ := le_trans (by simpa using hμ m hm) (re_le_norm _)
  have eC : A.C t ^ k = (A.Q ^ 2) ^ k * (A.μ.map fun m => ∏ j ∈ range k, ‖2 + t * I + m‖).prod := by simp [LFunctionData.C, mul_pow, Multiset.prod_map_pow]
  have nn (t : ℝ) : 0 ≤ (A.μ.map fun m => ∏ j ∈ range k, ‖1 / 2 - k + t * I + 2 * j + m‖ / (2 * Real.pi)).prod :=
    Multiset.prod_map_nonneg fun _ _ => by positivity
  obtain ⟨t', ht, hf⟩ := far A.μ t
  refine ⟨mul_pos (by positivity) (Multiset.prod_pos fun x hx => let ⟨m, hm, e⟩ := Multiset.mem_map.1 hx; e ▸ two_pos.trans_le (two m hm)), ?_, t', ht, ?_⟩
  · rw [K, eC, mul_assoc, mul_left_comm (_ ^ _) ((A.Q ^ 2) ^ k)]
    refine mul_le_mul (L t).2 (mul_le_mul_of_nonneg_left (prod_le fun m hm j hj => ⟨by positivity, (div_le_self (norm_nonneg _) (by linarith)).trans ?_⟩) (by positivity))
      (mul_nonneg (by positivity) (nn t)) (by positivity)
    have := abs_le.1 (near hj (t := t) (t' := t) (by simp) m)
    nlinarith [two m hm, show b ≤ b * (2 * Real.pi) by nlinarith]
  · have l : 1 ≤ Real.exp (c * A.μ.card) * ‖A.L (1 / 2 - k + t' * I + 2 * k)‖ := by
      have := (L t').1
      rwa [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)] at this
    rw [K, eC, mul_mul_mul_comm, mul_left_comm _ ((A.Q ^ 2) ^ k)]
    refine (mul_le_mul_of_nonneg_left (prod_le fun m hm j hj => ⟨by positivity, ?_⟩) (by positivity)).trans (le_mul_of_one_le_left (by have := nn t'; positivity) l)
    have := abs_le.1 (near hj ht m)
    have i : |t' + m.im| ≤ ‖(1 / 2 - k + t' * I + 2 * j + m : ℂ)‖ := le_trans (by simp) (abs_im_le_norm _)
    have := mul_le_mul_of_nonneg_left ((hf m hm).trans (mul_le_mul_of_nonneg_left i (by positivity))) (show (0 : ℝ) ≤ k + 3 by linarith)
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
    simp only [b]
    linarith
