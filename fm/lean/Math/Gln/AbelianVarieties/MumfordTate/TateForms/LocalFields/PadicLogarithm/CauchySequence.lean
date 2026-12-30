import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.PowerBounds

namespace MumfordTateTateForms

open IsUltrametricDist Filter Topology

variable {n : ℕ} {p : ℕ} [Fact p.Prime]

theorem clog_der_smul {J : Type} [Fintype J] [DecidableEq J] (a : ℚ_[p])
    (E : Matrix (Fin n) (Fin n) ℚ_[p]) (w : (J → Fin n) → ℚ_[p]) (I : J → Fin n) :
    der (a • E) w I = a * der E w I := by
  simp only [der, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring

theorem clog_der_tendsto {J : Type} [Fintype J] [DecidableEq J]
    (Y : ℕ → Matrix (Fin n) (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p])
    (hY : ∀ i j, Tendsto (fun m => Y m i j) atTop (𝓝 (X i j))) (w : (J → Fin n) → ℚ_[p])
    (I : J → Fin n) : Tendsto (fun m => der (Y m) w I) atTop (𝓝 (der X w I)) := by
  unfold der
  exact tendsto_finset_sum _ fun s _ => tendsto_finset_sum _ fun a _ => (hY a (I s)).const_mul _

theorem clog_inv_step (m : ℕ) : ((p : ℚ_[p]) ^ (m + 1))⁻¹ * p = ((p : ℚ_[p]) ^ m)⁻¹ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]

theorem clog_geom_eq (c : ℝ) (m : ℕ) :
    (((p : ℝ)⁻¹) ^ (m + 1))⁻¹ * (c * ((p : ℝ)⁻¹) ^ m) ^ 2 = c ^ 2 * p * ((p : ℝ)⁻¹) ^ m := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : ((p : ℝ)⁻¹) ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero hp0)
  calc (((p : ℝ)⁻¹) ^ (m + 1))⁻¹ * (c * ((p : ℝ)⁻¹) ^ m) ^ 2
      = c ^ 2 * p * ((p : ℝ)⁻¹) ^ m * ((((p : ℝ)⁻¹) ^ m)⁻¹ * ((p : ℝ)⁻¹) ^ m) := by
        rw [pow_succ, mul_inv, inv_inv]; ring
    _ = c ^ 2 * p * ((p : ℝ)⁻¹) ^ m := by rw [inv_mul_cancel₀ hq, mul_one]

theorem clog_mat_cauchy (R : Matrix (Fin n) (Fin n) ℚ_[p])
    (hR : entriesNormLe₂ ((p : ℝ) ^ 2)⁻¹ (R - 1)) (i j : Fin n) :
    CauchySeq (fun m : ℕ => (((p : ℚ_[p]) ^ m)⁻¹ • (R ^ (p ^ m) - 1)) i j) := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ ((((p : ℝ) ^ 2)⁻¹) ^ 2 * p) hr1 fun m => ?_
  set c := ((p : ℝ) ^ 2)⁻¹
  set r := (p : ℝ)⁻¹
  set E := R ^ (p ^ m) - 1 with hE
  have ih := clog_mat_bound R hR m
  have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hcm0 : 0 ≤ c * r ^ m := by positivity
  have hcm : c * r ^ m ≤ r := (mul_le_of_le_one_right hc0 hrm).trans hcr
  have hb := clog_binom_mat hcm0 (hcm.trans hr1.le) ih p
  have e1 : R ^ (p ^ (m + 1)) - 1 = (p : ℚ_[p]) • E + ((1 + E) ^ p - 1 - (p : ℚ_[p]) • E) := by
    have h1 : 1 + E = R ^ (p ^ m) := by rw [hE]; abel
    rw [h1, ← pow_mul, ← pow_succ]; abel
  have e2 : ((p : ℚ_[p]) ^ m)⁻¹ • E - ((p : ℚ_[p]) ^ (m + 1))⁻¹ • (R ^ (p ^ (m + 1)) - 1)
      = -(((p : ℚ_[p]) ^ (m + 1))⁻¹ • ((1 + E) ^ p - 1 - (p : ℚ_[p]) • E)) := by
    rw [e1, smul_add, smul_smul, clog_inv_step]; abel
  rw [dist_eq_norm, ← Matrix.sub_apply, e2, Matrix.neg_apply, norm_neg, Matrix.smul_apply,
    smul_eq_mul, norm_mul, clog_norm_ppow_inv, ← clog_geom_eq c m]
  exact mul_le_mul_of_nonneg_left (hb i j) (by positivity)

theorem clog_sc_cauchy (u : ℚ_[p]) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    CauchySeq (fun m : ℕ => ((p : ℚ_[p]) ^ m)⁻¹ * (u ^ (p ^ m) - 1)) := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ ((((p : ℝ) ^ 2)⁻¹) ^ 2 * p) hr1 fun m => ?_
  set c := ((p : ℝ) ^ 2)⁻¹
  set r := (p : ℝ)⁻¹
  set e := u ^ (p ^ m) - 1 with he
  have ih := clog_sc_bound u hu m
  have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hcm : c * r ^ m ≤ r := (mul_le_of_le_one_right hc0 hrm).trans hcr
  have hb := clog_binom_sc (e := e) (ih.trans (hcm.trans hr1.le)) p
  have e1 : u ^ (p ^ (m + 1)) - 1 = (p : ℚ_[p]) * e + ((1 + e) ^ p - 1 - (p : ℚ_[p]) * e) := by
    rw [he, pow_succ, pow_mul]; ring
  have e2 : ((p : ℚ_[p]) ^ m)⁻¹ * e - ((p : ℚ_[p]) ^ (m + 1))⁻¹ * (u ^ (p ^ (m + 1)) - 1)
      = -(((p : ℚ_[p]) ^ (m + 1))⁻¹ * ((1 + e) ^ p - 1 - (p : ℚ_[p]) * e)) := by
    rw [e1, mul_add, ← mul_assoc, clog_inv_step]; ring
  rw [dist_eq_norm, e2, norm_neg, norm_mul, clog_norm_ppow_inv, ← clog_geom_eq c m]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) ih 2

end MumfordTateTateForms
