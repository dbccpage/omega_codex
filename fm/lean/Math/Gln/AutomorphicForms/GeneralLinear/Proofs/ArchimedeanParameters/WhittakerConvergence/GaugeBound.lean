import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.UnequalRank
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerConvergence.Telescoping

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

lemma mp_norm (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  unfold mp; rw [Complex.norm_exp, Real.rpow_def_of_pos ht]; simp [mul_comm]

lemma norm_det_of_unitary (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) : ‖o.val.det‖ = 1 := by
  have h : o.val.det * star o.val.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ho, Matrix.det_one]
  rw [RCLike.star_def, RCLike.mul_conj] at h
  have h2 : ‖o.val.det‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg o.val.det]

lemma modulus_det_diagonal_mul_unitary (T : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) : md (dg T * o).val.det = ∏ i, md (T i).val := by
  have : (dg T * o).val.det = (∏ i, (T i).val) * o.val.det := by
    rw [Units.val_mul, Matrix.det_mul]; congr 1; simp [dg]
  unfold md
  rw [this, norm_mul, norm_det_of_unitary o ho, mul_one, norm_prod, Finset.prod_pow]

lemma lrow_eq_val_apply_of_not_lt (x : GL (Fin r) 𝕜) (i : Fin r) (hi : ¬ i.val + 1 < r) (b : Fin r) : ArchimedeanWhittaker.lastRow₃ x b = x.val i b := by
  unfold ArchimedeanWhittaker.lastRow₃
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega)]
  · intro a _ ha
    rw [if_neg]; intro h; apply ha; apply Fin.ext; omega
  · simp

lemma last_bd (T : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) (i : Fin r) (hi : ¬ i.val + 1 < r) (R : ℝ)
    (hR : ‖ArchimedeanWhittaker.lastRow₃ (dg T * o)‖ ≤ R) : ‖(T i).val‖ ≤ 1 + r * R ^ 2 := by
  have h1 : ∑ b, ‖o.val i b‖ ^ 2 = 1 := by
    have h := congrFun (congrFun ho i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have e : ∀ b, o.val i b * o.val.conjTranspose b i = ((‖o.val i b‖ ^ 2 : ℝ) : 𝕜) := fun b => by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    simp only [e] at h
    exact_mod_cast h
  have h2 : ∀ b, ArchimedeanWhittaker.lastRow₃ (dg T * o) b = (T i).val * o.val i b := fun b => by
    rw [lrow_eq_val_apply_of_not_lt _ i hi, Units.val_mul]
    show ((Matrix.diagonal fun i => (T i).val) * o.val) i b = _
    rw [Matrix.diagonal_mul]
  have h3 : ‖(T i).val‖ ^ 2 = ∑ b, ‖ArchimedeanWhittaker.lastRow₃ (dg T * o) b‖ ^ 2 := by
    simp only [h2, norm_mul, mul_pow]
    rw [← Finset.mul_sum, h1, mul_one]
  have h4 : ∑ b, ‖ArchimedeanWhittaker.lastRow₃ (dg T * o) b‖ ^ 2 ≤ r * R ^ 2 := by
    calc _ ≤ ∑ _b : Fin r, R ^ 2 := Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ b).trans hR) 2
      _ = _ := by simp
  nlinarith [norm_nonneg (T i).val]

lemma rt1 (T : Fin r → 𝕜ˣ) (i : Fin r) (h : i.val + 1 < r) : ‖(T i).val‖ = ‖(rt T i).val‖ * ‖(T ⟨i.val + 1, h⟩).val‖ := by
  unfold rt
  rw [dif_pos h, ← norm_mul, ← Units.val_mul, inv_mul_cancel_right]

lemma rt2 (T : Fin r → 𝕜ˣ) (i : Fin r) (h : ¬ i.val + 1 < r) : ‖(T i).val‖ = ‖(rt T i).val‖ := by
  unfold rt
  rw [dif_neg h, inv_one, mul_one]

lemma unipotent_one₂ : Uni (1 : GL (Fin r) 𝕜) := fun a b _ => by simp [Matrix.one_apply]

lemma height_pos₂ (T : Fin r → 𝕜ˣ) : 0 < hgt T := by
  unfold hgt
  exact Finset.prod_pos fun j _ => lt_max_of_lt_left (norm_pos_iff.2 (T j).ne_zero)

theorem s1 (W : GL (Fin r) 𝕜 → ℂ) (r₀ : ℕ) (B : ℕ → ℝ) (hG : HasGaugeBound r₀ B W) (Φ : (Fin r → 𝕜) → ℂ) (C R : ℝ) (hC : ∀ y, ‖Φ y‖ ≤ C)
    (hR : ∀ y, Φ y ≠ 0 → ‖y‖ ≤ R) (N : ℕ) (T : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) :
    ‖W (dg T * o)‖ * ‖Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o))‖ * (∏ i, (1 + ‖(rt T i).val‖)) ^ N ≤ (|B N| * (C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r)) * hgt T ^ r₀ := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have e : (∏ i, (1 + ‖(rt T i).val‖)) ^ N = (∏ i : Fin r, (if i.val + 1 < r then (1 + ‖(rt T i).val‖) ^ N else 1)) *
      ∏ i : Fin r, (if i.val + 1 < r then 1 else (1 + ‖(rt T i).val‖) ^ N) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have A : ‖W (dg T * o)‖ * ∏ i : Fin r, (if i.val + 1 < r then (1 + ‖(rt T i).val‖) ^ N else 1) ≤ |B N| * hgt T ^ r₀ := by
    have := hG N 1 T o unipotent_one₂ ho
    rw [one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (height_pos₂ T) _).le)
  have p0 : 0 ≤ ∏ i : Fin r, (if i.val + 1 < r then 1 else (1 + ‖(rt T i).val‖) ^ N) :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
  have Bq : ‖Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o))‖ * ∏ i : Fin r, (if i.val + 1 < r then 1 else (1 + ‖(rt T i).val‖) ^ N) ≤ C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r := by
    by_cases hz : Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o)) = 0
    · rw [hz, norm_zero, zero_mul]; positivity
    · refine mul_le_mul (hC _) ?_ p0 C0
      calc _ ≤ ∏ _i : Fin r, (1 + (1 + r * R ^ 2)) ^ N := Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => by
            split_ifs with h
            · exact one_le_pow₀ (by nlinarith [sq_nonneg R, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
            · refine pow_le_pow_left₀ (by positivity) ?_ N
              rw [← rt2 T i h]
              linarith [last_bd T o ho i h R (hR _ hz)]
        _ = _ := by simp
  rw [e]
  calc _ = (‖W (dg T * o)‖ * ∏ i : Fin r, (if i.val + 1 < r then (1 + ‖(rt T i).val‖) ^ N else 1)) *
        (‖Φ (ArchimedeanWhittaker.lastRow₃ (dg T * o))‖ * ∏ i : Fin r, (if i.val + 1 < r then 1 else (1 + ‖(rt T i).val‖) ^ N)) := by ring
    _ ≤ (|B N| * hgt T ^ r₀) * (C * ((1 + (1 + r * R ^ 2)) ^ N) ^ r) := mul_le_mul A Bq (mul_nonneg (norm_nonneg _) p0) (by have := height_pos₂ T; positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
