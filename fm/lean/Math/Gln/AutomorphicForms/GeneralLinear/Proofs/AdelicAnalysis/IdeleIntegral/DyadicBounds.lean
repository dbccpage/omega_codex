import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Convergence

open NumberField IsDedekindDomain Filter RamanujanSelberg MeasureTheory NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

def nP (w : InfinitePlace k) (a : (Ad k)ˣ) : ℝ := normAtPlace w (pinf a.val)

theorem nP_map_mul (w : InfinitePlace k) (a b : (Ad k)ˣ) : nP w (a * b) = nP w a * nP w b := by
  simp only [nP, Units.val_mul, map_mul]

theorem zero_lt_nP (w : InfinitePlace k) (a : (Ad k)ˣ) : 0 < nP w a := by
  have h : nP w a * nP w a⁻¹ = 1 := by
    rw [← nP_map_mul, mul_inv_cancel]; simp [nP]
  have h0 : 0 ≤ nP w a := normAtPlace_nonneg w _
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h; exact absurd h zero_ne_one

def DyadicPiece (j : InfinitePlace k → ℤ) : Set (Ad k)ˣ :=
  {a | a ∈ H0 k ∧ ∀ w, (2 : ℝ) ^ (j w) ≤ nP w a ∧ nP w a ≤ (2 : ℝ) ^ (j w + 1)}

theorem ln_eq_sum_mult_mul_log_nP_of_mem_H0 {a : (Ad k)ˣ} (h : a ∈ H0 k) : ln a = ∑ w : InfinitePlace k, (mult w : ℝ) * Real.log (nP w a) := by
  have h1 : ∏ᶠ v, ‖pv v a.val‖ = 1 := by
    rw [finprod_congr h]; exact finprod_one
  rw [ln, h1, mul_one, mixedEmbedding.norm_apply]
  change Real.log (∏ w, nP w a ^ w.mult) = _
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (zero_lt_nP w a).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem le_norm (w : InfinitePlace k) (a : (Ad k)ˣ) : nP w a ≤ ‖pinf a.val‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w (pinf a.val)) (Finset.mem_univ w)

theorem norm_le {a : (Ad k)ˣ} {C : ℝ} (h : ∀ w, nP w a ≤ C) : ‖pinf a.val‖ ≤ C := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun w _ => h w

theorem cover (a : (Ad k)ˣ) (h : a ∈ H0 k) : a ∈ ⋃ j, DyadicPiece (k := k) j := by
  refine Set.mem_iUnion.2 ⟨fun w => Int.log 2 (nP w a), h, fun w => ⟨?_, ?_⟩⟩
  · exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) (zero_lt_nP w a)
  · exact_mod_cast (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (nP w a)).le

theorem bound (σ : ℝ) (hσ : 0 < σ) (N₀ : ℕ) (j : InfinitePlace k → ℤ) {a : (Ad k)ˣ} (h : a ∈ DyadicPiece j) :
    ((1 + ‖pinf a.val‖) ^ (N₀ * Fintype.card (InfinitePlace k)))⁻¹ * Real.exp (σ * ln a) ≤
      ∏ w : InfinitePlace k, (2 : ℝ) ^ (σ * (mult w : ℕ) * ((j w : ℝ) + 1)) / (1 + (2 : ℝ) ^ (j w)) ^ N₀ := by
  have hp : ∀ w : InfinitePlace k, (0 : ℝ) < (1 + (2 : ℝ) ^ (j w)) ^ N₀ := fun w => by positivity
  rw [Finset.prod_div_distrib, div_eq_mul_inv, mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun w _ => by positivity)
  · rw [ln_eq_sum_mult_mul_log_nP_of_mem_H0 h.1, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun w _ => (Real.exp_pos _).le) fun w _ => ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log (nP w a) ≤ ((j w : ℝ) + 1) * Real.log 2 := by
      have := Real.log_le_log (zero_lt_nP w a) (h.2 w).2
      rw [Real.log_zpow] at this
      push_cast at this
      exact this
    have h2 : (0 : ℝ) ≤ σ * (mult w : ℝ) := by positivity
    calc σ * ((mult w : ℝ) * Real.log (nP w a)) = σ * (mult w : ℝ) * Real.log (nP w a) := by ring
      _ ≤ σ * (mult w : ℝ) * (((j w : ℝ) + 1) * Real.log 2) := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  · refine inv_anti₀ (Finset.prod_pos fun w _ => hp w) ?_
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun w _ => (hp w).le) fun w _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := (h.2 w).1.trans (le_norm w a)
    linarith

theorem A0_sub : DyadicPiece (k := k) 0 ⊆ {a : (Ad k)ˣ | a.val ∈ box 2 ∧ (0 : ℝ) ≤ ln a} := by
  intro a h
  refine ⟨⟨norm_le fun w => by simpa using (h.2 w).2, fun v => (h.1 v).le⟩, ?_⟩
  rw [ln_eq_sum_mult_mul_log_nP_of_mem_H0 h.1]
  refine Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.log_nonneg ?_)
  simpa using (h.2 w).1

theorem exS (hb : AdeleComponentProperties k) (j : InfinitePlace k → ℤ) :
    ∃ s : (Ad k)ˣ, (∀ v, pv v s.val = 1) ∧ ∀ w, nP w s = (2 : ℝ) ^ (j w) := by
  let e : (InfinitePlace k → ℤ) → EE k := fun j => (fun w => (2 : ℝ) ^ (j w.1), fun w => (2 : ℂ) ^ (j w.1))
  have he : e j * e (-j) = 1 := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · simp only [e, Prod.fst_mul, Pi.mul_apply, Pi.neg_apply, zpow_neg, Prod.fst_one, Pi.one_apply]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))
    · simp only [e, Prod.snd_mul, Pi.mul_apply, Pi.neg_apply, zpow_neg, Prod.snd_one, Pi.one_apply]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))
  obtain ⟨x, hx1, hx2⟩ := hb.ex (e j) (fun _ => 1) (Eventually.of_forall fun v => by simp)
  obtain ⟨y, hy1, hy2⟩ := hb.ex (e (-j)) (fun _ => 1) (Eventually.of_forall fun v => by simp)
  have hxy : x * y = 1 := hb.ext _ _ (by rw [map_mul, hx1, hy1, map_one, he])
    (fun v => by rw [map_mul, hx2, hy2, map_one, one_mul])
  refine ⟨⟨x, y, hxy, by rw [mul_comm, hxy]⟩, hx2, fun w => ?_⟩
  show normAtPlace w (pinf x) = _
  rw [hx1]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]; simp [e, norm_zpow]
  · rw [normAtPlace_apply_of_isComplex hw]; simp [e, norm_zpow]

theorem shift (hb : AdeleComponentProperties k) (j : InfinitePlace k → ℤ) : ∃ s : (Ad k)ˣ, DyadicPiece j ⊆ (s * ·) ⁻¹' DyadicPiece (k := k) 0 := by
  obtain ⟨s, hs1, hs2⟩ := exS hb (-j)
  refine ⟨s, fun a h => ⟨fun v => ?_, fun w => ?_⟩⟩
  · rw [Units.val_mul, map_mul, hs1, one_mul]; exact h.1 v
  · have h2 : (0 : ℝ) < (2 : ℝ) ^ (j w) := by positivity
    rw [nP_map_mul, hs2, Pi.neg_apply, zpow_neg, Pi.zero_apply, zpow_zero, zero_add, zpow_one]
    have h3 := (h.2 w).2
    rw [zpow_add_one₀ (by norm_num)] at h3
    constructor
    · rw [← inv_mul_cancel₀ h2.ne']
      exact mul_le_mul_of_nonneg_left (h.2 w).1 (by positivity)
    · calc ((2 : ℝ) ^ (j w))⁻¹ * nP w a ≤ ((2 : ℝ) ^ (j w))⁻¹ * ((2 : ℝ) ^ (j w) * 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 := by rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]

end GeneralLinearForms.Proofs₂.IdeleIntegralInfinitePlaces
