import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicTensorProduct
def pw (s : Multiset ℂ) (m : ℕ) : ℂ := (s.map (· ^ m)).sum
theorem powerSum_cons₂ (a : ℂ) (s : Multiset ℂ) (m : ℕ) : pw (a ::ₘ s) m = a ^ m + pw s m := by simp [pw]
theorem pw_zero_left (m : ℕ) : pw 0 m = 0 := by simp [pw]
theorem powerSum_add₃ (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by simp [pw]
theorem powerSum_map_mul (c : ℂ) (s : Multiset ℂ) (m : ℕ) : pw (s.map (c * ·)) m = c ^ m * pw s m := by
  induction s using Multiset.induction_on with
  | empty => simp [pw]
  | cons a s ih => rw [Multiset.map_cons, powerSum_cons₂, powerSum_cons₂, ih, mul_pow]; ring
theorem powerSum_tensor₂ (s t : Multiset ℂ) (m : ℕ) : pw (tens s t) m = pw s m * pw t m := by
  induction s using Multiset.induction_on with
  | empty => simp [pw, tens]
  | cons a s ih =>
    have : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
    rw [this, powerSum_add₃, ih, powerSum_map_mul, powerSum_cons₂]; ring
theorem powerSum_map_conj (s : Multiset ℂ) (m : ℕ) : pw (s.map (starRingEnd ℂ)) m = (starRingEnd ℂ) (pw s m) := by
  induction s using Multiset.induction_on with
  | empty => simp [pw]
  | cons a s ih => rw [Multiset.map_cons, powerSum_cons₂, powerSum_cons₂, ih, map_add, map_pow]
theorem hasSum_log1 {w : ℂ} (h : ‖w‖ < 1) :
    HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℂ) + 1)) (-Complex.log (1 - w)) := by
  have := (hasSum_nat_add_iff' (f := fun n : ℕ => w ^ n / (n : ℂ)) 1).2 (Complex.hasSum_taylorSeries_neg_log h)
  simpa using this
theorem hasSum_log (W : Multiset ℂ) (h : ∀ w ∈ W, ‖w‖ < 1) :
    HasSum (fun m : ℕ => pw W (m + 1) / ((m : ℂ) + 1)) (W.map fun w => -Complex.log (1 - w)).sum ∧
      (W.map fun w => (1 - w)⁻¹).prod = Complex.exp (W.map fun w => -Complex.log (1 - w)).sum := by
  induction W using Multiset.induction_on with
  | empty => simpa [pw] using hasSum_zero
  | cons a W ih =>
    obtain ⟨i1, i2⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have ha := h a (Multiset.mem_cons_self _ _)
    have a1 : 1 - a ≠ 0 := fun e => by
      have : a = 1 := by linear_combination -e
      rw [this] at ha; simp at ha
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine ⟨?_, ?_⟩
    · have := (hasSum_log1 ha).add i1
      convert this using 2 with m
      rw [powerSum_cons₂]; ring
    · rw [Complex.exp_add, ← i2, Complex.exp_neg, Complex.exp_log a1]
theorem eval_eulerPolynomial_eq_prod (s : Multiset ℂ) (x : ℂ) : (eulerPolynomial₂ s).eval x = (s.map fun a => 1 - a * x).prod := by
  simp [eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
theorem eul_norm (s : Multiset ℂ) (x : ℝ) (x0 : 0 ≤ x) (h : ∀ a ∈ s, ‖a‖ ^ 2 * x < 1) :
    ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw s (m + 1)‖ ^ 2 * x ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens s (s.map (starRingEnd ℂ)))).eval (x : ℂ))⁻¹‖ = Real.exp ρ := by
  set t := tens s (s.map (starRingEnd ℂ)) with ht
  set W := t.map ((x : ℂ) * ·) with hW
  have hm : ∀ w ∈ W, ‖w‖ < 1 := fun w hw => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hw
    simp only [ht, tens, Multiset.mem_bind, Multiset.mem_map] at hc
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hc
    have e1 := h a ha
    have e2 := h b hb
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg x0]
    have : ‖a‖ * ‖b‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    nlinarith
  obtain ⟨h1, h2⟩ := hasSum_log W hm
  set Λ := (W.map fun w => -Complex.log (1 - w)).sum with hΛ
  have e : ∀ m : ℕ, pw W (m + 1) / ((m : ℂ) + 1) =
      ((‖pw s (m + 1)‖ ^ 2 * x ^ (m + 1) / ((m : ℝ) + 1) : ℝ) : ℂ) := fun m => by
    rw [hW, powerSum_map_mul, ht, powerSum_tensor₂, powerSum_map_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp only [e] at h1
  refine ⟨Λ.re, ?_, ?_⟩
  · have h3 := Complex.reCLM.hasSum h1
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h3
    exact h3
  · rw [← Complex.norm_exp, ← h2, eval_eulerPolynomial_eq_prod, hW, Multiset.map_map, ← Multiset.prod_map_inv]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [mul_comm]
theorem prod_le_of {ι : Type} (D : ι × ℕ → ℝ) (hD : Summable D) (D0 : ∀ p, 0 ≤ D p) (E : ι → ℂ) (r : ι → ℕ → ℝ) (ρ : ι → ℝ)
    (hr : ∀ i, HasSum (r i) (ρ i)) (hE : ∀ i, ‖E i‖ = Real.exp (ρ i)) (hl : ∀ i m, r i m ≤ D (i, m)) {L : ℂ}
    (hL : HasProd E L) : ‖L‖ ≤ Real.exp (∑' p, D p) := by
  have hf : ∀ i, Summable fun m => D (i, m) := fun i =>
    hD.comp_injective (i := fun m => ((i, m) : ι × ℕ)) fun a b e => (Prod.mk.inj e).2
  have hg : Summable fun i => ∑' m, D (i, m) := hD.prod
  have l1 : ∀ i, ρ i ≤ ∑' m, D (i, m) := fun i => hasSum_le (hl i) (hr i) (hf i).hasSum
  refine le_of_tendsto ((continuous_norm.tendsto _).comp hL) (Eventually.of_forall fun F => ?_)
  simp only [Function.comp, norm_prod, hE]
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [hD.tsum_prod]
  exact (Finset.sum_le_sum fun i _ => l1 i).trans (hg.sum_le_tsum F fun i _ => tsum_nonneg fun m => D0 _)
end CMBaseChange
