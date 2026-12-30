import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem nice_jet (h : Std Φ K l) {ι : Type} (C₀ C₁ : ℕ) : ∃ C, ∀ ν ≠ 0, ∀ W ≠ 0, ∀ N (X : Tow Φ K N) (x : ι × (Fin g →₀ ℕ) → X.S)
    (F : MvPolynomial (ι × (Fin g →₀ ℕ)) ℤ), (∀ v, X.Nice (C₀ * ν) (C₀ * ν * (v.2.degree + 1) * Nat.log 2 (v.2.degree + 2)) (x v)) →
    F.IsHomogeneous (C₁ * W) → (∀ μ ∈ F.support, (μ.sum fun v m => m * v.2.degree) ≤ C₁ * W) →
    ∑ μ ∈ F.support, |F.coeff μ| ≤ (W + 1) ^ (C₁ * W) →
    X.Nice (C * (ν + Nat.log 2 (W + 2))) (C * ν * W * Nat.log 2 (W + 2)) (MvPolynomial.aeval x F) := by
  classical
  have hC₁ : C₁ < 2 ^ (Nat.log 2 C₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) C₁
  refine ⟨(2 * C₀ * C₁ * (Nat.log 2 C₁ + 1 + 1) + 2 * C₁) + (C₀ + (Nat.log 2 C₁ + 1) + 2), ?_⟩
  set a := Nat.log 2 C₁ + 1 with ha
  intro ν hν W hW N X x F hx hF hdeg hcoef
  set L := Nat.log 2 (W + 2) with hL
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hWL : W + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr hν
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr hW
  have hlog : ∀ d ≤ C₁ * W, Nat.log 2 (d + 2) ≤ a + L := by
    intro d hd
    have e1 : (C₁ + 1) * (W + 2) ≤ 2 ^ a * (W + 2) := Nat.mul_le_mul_right _ hC₁
    have e2 : 2 ^ a * (W + 2) < 2 ^ a * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hWL (by positivity)
    have e3 : d + 2 < 2 ^ (a + L + 1) := by
      rw [show a + L + 1 = a + (L + 1) by ring, pow_add]
      nlinarith
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) e3)
  have hk1 : C₁ * W ≤ 2 ^ (a + L + 1) := by
    rw [show a + L + 1 = a + (L + 1) by ring, pow_add]
    exact Nat.mul_le_mul hC₁.le (by omega)
  have haL : a + L ≤ (a + 1) * L := by nlinarith
  have hprod : ∀ μ ∈ F.support, X.Nice (C₀ * ν + (a + L + 1)) (2 * C₀ * C₁ * (a + 1) * ν * W * L)
      (∏ v ∈ μ.support, x v ^ μ v) := by
    intro μ hμ
    have hw := hF (MvPolynomial.mem_support_iff.mp hμ)
    have hsum : ∑ v ∈ μ.support, μ v = C₁ * W := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]; exact hw
    have hd0 := hdeg μ hμ
    rw [Finsupp.sum] at hd0
    have hdv : ∀ v ∈ μ.support, μ v * v.2.degree ≤ C₁ * W := fun v hv =>
      le_trans (Finset.single_le_sum (f := fun v => μ v * v.2.degree) (fun _ _ => Nat.zero_le _) hv) hd0
    have hrw : ∏ v ∈ μ.support, x v ^ μ v =
        ∏ p ∈ μ.support.sigma (fun v => (Finset.univ : Finset (Fin (μ v)))), x p.1 := by
      rw [Finset.prod_sigma]; simp
    have hcard : (μ.support.sigma fun v => (Finset.univ : Finset (Fin (μ v)))).card = C₁ * W := by
      rw [Finset.card_sigma]; simpa using hsum
    rw [hrw]
    have hp := Tow.Nice.prod h (μ.support.sigma fun v => (Finset.univ : Finset (Fin (μ v))))
      (fun p => C₀ * ν * (p.1.2.degree + 1) * Nat.log 2 (p.1.2.degree + 2)) (fun p => x p.1) (C₀ * ν) (a + L + 1)
      (fun p _ => hx p.1) (by rw [hcard]; exact hk1)
    refine Tow.Nice.mono h hp le_rfl ?_
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc ∑ v ∈ μ.support, μ v * (C₀ * ν * (v.2.degree + 1) * Nat.log 2 (v.2.degree + 2))
        ≤ ∑ v ∈ μ.support, (C₀ * ν * (a + L)) * (μ v * v.2.degree + μ v) := by
          apply Finset.sum_le_sum
          intro v hv
          have h1 : 1 ≤ μ v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
          have hd : v.2.degree ≤ C₁ * W := by nlinarith [hdv v hv]
          have hl := hlog _ hd
          calc μ v * (C₀ * ν * (v.2.degree + 1) * Nat.log 2 (v.2.degree + 2))
              ≤ μ v * (C₀ * ν * (v.2.degree + 1) * (a + L)) := by gcongr
            _ = (C₀ * ν * (a + L)) * (μ v * v.2.degree + μ v) := by ring
      _ = (C₀ * ν * (a + L)) * (∑ v ∈ μ.support, μ v * v.2.degree + ∑ v ∈ μ.support, μ v) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (C₀ * ν * ((a + 1) * L)) * (C₁ * W + C₁ * W) := by
          gcongr <;> first | exact hd0 | exact hsum.le
      _ = 2 * C₀ * C₁ * (a + 1) * ν * W * L := by ring
  have hk2 : ∑ μ ∈ F.support, |F.coeff μ| ≤ 2 ^ ((L + 1) * (C₁ * W)) := by
    refine le_trans hcoef ?_
    have e : ((W : ℤ) + 1) ≤ 2 ^ (L + 1) := by exact_mod_cast (by omega : W + 1 ≤ 2 ^ (L + 1))
    calc ((W : ℤ) + 1) ^ (C₁ * W) ≤ ((2 : ℤ) ^ (L + 1)) ^ (C₁ * W) := pow_le_pow_left₀ (by positivity) e _
      _ = 2 ^ ((L + 1) * (C₁ * W)) := (pow_mul _ _ _).symm
  have hs := Tow.Nice.sum h F.support F.coeff (fun μ => ∏ v ∈ μ.support, x v ^ μ v) (C₀ * ν + (a + L + 1))
    (2 * C₀ * C₁ * (a + 1) * ν * W * L) ((L + 1) * (C₁ * W)) hprod hk2
  have heq : MvPolynomial.aeval x F = ∑ μ ∈ F.support, F.coeff μ • ∏ v ∈ μ.support, x v ^ μ v := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [zsmul_eq_mul]; simp
  rw [heq]
  refine Tow.Nice.mono h hs ?_ ?_
  · have e1 : C₀ * ν + (a + L + 1) ≤ (C₀ + a + 2) * (ν + L) := by
      nlinarith [Nat.zero_le (C₀ * L), Nat.zero_le (a * L), Nat.zero_le (a * ν)]
    exact le_trans e1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · have e1 : (L + 1) * (C₁ * W) ≤ 2 * C₁ * (ν * W * L) := by
      have : L + 1 ≤ 2 * (ν * L) := by nlinarith
      calc (L + 1) * (C₁ * W) ≤ (2 * (ν * L)) * (C₁ * W) := Nat.mul_le_mul_right _ this
        _ = 2 * C₁ * (ν * W * L) := by ring
    calc 2 * C₀ * C₁ * (a + 1) * ν * W * L + (L + 1) * (C₁ * W)
        ≤ 2 * C₀ * C₁ * (a + 1) * (ν * W * L) + 2 * C₁ * (ν * W * L) := by
          rw [show 2 * C₀ * C₁ * (a + 1) * ν * W * L = 2 * C₀ * C₁ * (a + 1) * (ν * W * L) by ring]
          exact Nat.add_le_add_left e1 _
      _ = (2 * C₀ * C₁ * (a + 1) + 2 * C₁) * (ν * W * L) := by ring
      _ ≤ ((2 * C₀ * C₁ * (a + 1) + 2 * C₁) + (C₀ + a + 2)) * (ν * W * L) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = ((2 * C₀ * C₁ * (a + 1) + 2 * C₁) + (C₀ + a + 2)) * ν * W * L := by ring

end MumfordTateTateForms.LG
