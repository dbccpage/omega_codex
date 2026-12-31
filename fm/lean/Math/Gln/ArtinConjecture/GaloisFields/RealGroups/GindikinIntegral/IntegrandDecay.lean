import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoefficientAtIdentity
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem poly_growth {σ : Type} (P : MvPolynomial σ ℂ) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∀ x : σ → ℂ, (∀ p, ‖x p‖ ≤ R) → ‖MvPolynomial.eval x P‖ ≤ C * R ^ M := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun R _ x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C1, M1, hC1, h1⟩ := hp
    obtain ⟨C2, M2, hC2, h2⟩ := hq
    refine ⟨C1 + C2, max M1 M2, add_nonneg hC1 hC2, fun R hR x hx => ?_⟩
    rw [map_add]
    have e1 : R ^ M1 ≤ R ^ max M1 M2 := pow_le_pow_right₀ hR (le_max_left _ _)
    have e2 : R ^ M2 ≤ R ^ max M1 M2 := pow_le_pow_right₀ hR (le_max_right _ _)
    calc ‖MvPolynomial.eval x p + MvPolynomial.eval x q‖ ≤ ‖MvPolynomial.eval x p‖ + ‖MvPolynomial.eval x q‖ :=
          norm_add_le _ _
      _ ≤ C1 * R ^ M1 + C2 * R ^ M2 := add_le_add (h1 R hR x hx) (h2 R hR x hx)
      _ ≤ C1 * R ^ max M1 M2 + C2 * R ^ max M1 M2 :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hC1) (mul_le_mul_of_nonneg_left e2 hC2)
      _ = (C1 + C2) * R ^ max M1 M2 := by ring
  | mul_X p n hp =>
    obtain ⟨C1, M1, hC1, h1⟩ := hp
    refine ⟨C1, M1 + 1, hC1, fun R hR x hx => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h1 R hR x hx) (hx n) (norm_nonneg _) (mul_nonneg hC1 (pow_nonneg (by linarith) _))

theorem quad_form {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) (t : ℂ) :
    star (Pi.single a 1 + t • Pi.single b 1 : Fin N → ℂ) ⬝ᵥ (Y *ᵥ (Pi.single a 1 + t • Pi.single b 1)) =
      Y a a + t * Y a b + star t * Y b a + star t * t * Y b b := by
  simp [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, star_add, Pi.star_single,
    dotProduct_smul, smul_dotProduct, star_smul]
  ring

theorem pow_mul_exp_neg_le_factorial (K : ℕ) (t : ℝ) (ht : 0 ≤ t) : t ^ K * Real.exp (-t) ≤ K.factorial := by
  have h := Real.pow_div_factorial_le_exp t ht K
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  linarith

theorem hm_apply_diag {N : ℕ} (y : Fin N → Fin N → ℝ) (c : Fin N) : hm y c c = (y c c : ℂ) := by
  simp [hm]

theorem diag_nn {N : ℕ} (y : Fin N → Fin N → ℝ) (hy : (hm y).PosDef) (c : Fin N) : 0 ≤ y c c := by
  have h := hy.posSemidef.diag_nonneg (i := c)
  rw [hm_apply_diag] at h
  exact_mod_cast h

theorem entry_bd {N : ℕ} (y : Fin N → Fin N → ℝ) (hy : (hm y).PosDef) (a b : Fin N) :
    |y a b| ≤ ∑ c, y c c := by
  have hps := posSemidef_iff_dotProduct_mulVec.1 hy.posSemidef
  have hd := diag_nn y hy
  have hT : ∀ c, y c c ≤ ∑ c, y c c := fun c =>
    Finset.single_le_sum (fun c _ => hd c) (Finset.mem_univ c)
  by_cases hab : a = b
  · subst hab; rw [abs_of_nonneg (hd a)]; exact hT a
  · have hq : ∀ t : ℂ, 0 ≤ (hm y a a + t * hm y a b + star t * hm y b a + star t * t * hm y b b).re := by
      intro t
      rw [← quad_form]
      exact (Complex.le_def.1 (hps.2 _)).1
    have h1 := hq 1
    have h2 := hq (-1)
    have h3 := hq I
    have h4 := hq (-I)
    simp [hm] at h1 h2 h3 h4
    have hsum : y a a + y b b ≤ ∑ c, y c c := by
      calc y a a + y b b = ∑ c ∈ {a, b}, y c c := (Finset.sum_pair (f := fun c => y c c) hab).symm
        _ ≤ ∑ c, y c c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hd c)
    rw [abs_le]
    constructor <;> linarith

theorem norm_le_tr {N : ℕ} (y : Fin N → Fin N → ℝ) (hy : (hm y).PosDef) : ‖y‖ ≤ ∑ c, y c c := by
  have hT : 0 ≤ ∑ c, y c c := Finset.sum_nonneg fun c _ => diag_nn y hy c
  refine (pi_norm_le_iff_of_nonneg hT).2 fun a => (pi_norm_le_iff_of_nonneg hT).2 fun b => ?_
  rw [Real.norm_eq_abs]
  exact entry_bd y hy a b

theorem norm_hm_entry_le_two_mul_norm {N : ℕ} (y : Fin N → Fin N → ℝ) (a b : Fin N) : ‖hm y a b‖ ≤ 2 * ‖y‖ := by
  have e1 : ‖y a b‖ ≤ ‖y‖ := (norm_le_pi_norm (y a) b).trans (norm_le_pi_norm y a)
  have e2 : ‖y b a‖ ≤ ‖y‖ := (norm_le_pi_norm (y b) a).trans (norm_le_pi_norm y b)
  simp only [hm, of_apply]
  calc ‖(((y a b + y b a) / 2 : ℝ) : ℂ) + I * (((y a b - y b a) / 2 : ℝ) : ℂ)‖
      ≤ ‖(((y a b + y b a) / 2 : ℝ) : ℂ)‖ + ‖I * (((y a b - y b a) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |(y a b + y b a) / 2| + |(y a b - y b a) / 2| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 2 * ‖y‖ := by
        rw [Real.norm_eq_abs] at e1 e2
        have h5 := abs_add_le (y a b) (y b a)
        have h6 := abs_add_le (y a b) (-(y b a))
        rw [abs_neg, ← sub_eq_add_neg] at h6
        rw [abs_div, abs_div, abs_two]
        linarith

def detPolynomial (N : ℕ) : MvPolynomial (Fin N × Fin N) ℂ := (Matrix.of fun i j => MvPolynomial.X (i, j)).det

theorem eval_detPolynomial {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    MvPolynomial.eval (fun p => A p.1 p.2) (detPolynomial N) = A.det := by
  rw [detPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

def GindikinIntegrandAtOne (N m : ℕ) (P : MvPolynomial (Fin N × Fin N) ℂ) (s : ℂ) (y : Fin N → Fin N → ℝ) : ℂ :=
  ((hm y).det.re : ℂ) ^ s * cexp (-(hm y).trace) * I ^ (N * (N - 1) / 2) *
    (((hm y).det ^ N)⁻¹ * (MvPolynomial.eval (fun x => hm y x.1 x.2) P / (hm y).det ^ m))

theorem growth_R {N : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
    ∀ y : Fin N → Fin N → ℝ, ‖MvPolynomial.eval (fun x => hm y x.1 x.2) P‖ ≤ C * (1 + ‖y‖) ^ M := by
  obtain ⟨C, M, hC, h⟩ := poly_growth P
  refine ⟨C * 2 ^ M, M, mul_nonneg hC (pow_nonneg (by norm_num) _), fun y => ?_⟩
  have hR : 1 ≤ 2 * (1 + ‖y‖) := by have := norm_nonneg y; linarith
  have := h (2 * (1 + ‖y‖)) hR (fun x => hm y x.1 x.2) (fun x => by
    have := norm_hm_entry_le_two_mul_norm y x.1 x.2; have := norm_nonneg y; linarith)
  rw [mul_pow] at this
  linarith

theorem norm_Fo_eq_of_posDef {N m : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) (s : ℂ) (y : Fin N → Fin N → ℝ)
    (hy : (hm y).PosDef) : ‖GindikinIntegrandAtOne N m P s y‖ = (hm y).det.re ^ (s.re - N - m) * Real.exp (-∑ c, y c c) *
      ‖MvPolynomial.eval (fun x => hm y x.1 x.2) P‖ := by
  have hpos := Complex.pos_iff.1 (PosDef.det_pos hy)
  set B := (hm y).det.re with hB
  have hB0 : 0 < B := hpos.1
  have hdet : (hm y).det = (B : ℂ) := Complex.ext (by simp [hB]) (by simp [hpos.2.symm])
  have htr : (hm y).trace = ((∑ c, y c c : ℝ) : ℂ) := by
    simp only [trace, diag, hm_apply_diag]; push_cast; rfl
  simp only [GindikinIntegrandAtOne]
  rw [hdet, htr, Complex.ofReal_re, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_div, norm_pow, norm_pow, norm_pow,
    Complex.norm_I, one_pow, Complex.norm_cpow_eq_rpow_re_of_pos hB0, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hB0]
  simp only [neg_re, ofReal_re]
  have e : B ^ s.re = B ^ (s.re - N - m) * B ^ N * B ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
    congr 1; ring
  rw [e]
  have h1 : B ^ N ≠ 0 := pow_ne_zero _ hB0.ne'
  have h2 : B ^ m ≠ 0 := pow_ne_zero _ hB0.ne'
  field_simp

theorem exists_norm_Fo_le_one_add_norm_rpow {N m : ℕ} (P : MvPolynomial (Fin N × Fin N) ℂ) (s : ℂ) (hs : (N : ℝ) + m < s.re) :
    ∃ C : ℝ, ∀ y ∈ PosDefHermitianCone N, ‖GindikinIntegrandAtOne N m P s y‖ ≤ C * (1 + ‖y‖) ^ (-((N * N + 1 : ℕ) : ℝ)) := by
  obtain ⟨C1, M1, hC1, h1⟩ := growth_R P
  obtain ⟨C2, M2, hC2, h2⟩ := growth_R (detPolynomial N)
  set e := s.re - N - m with he_def
  have he : 0 < e := by rw [he_def]; linarith
  set K := ⌈e⌉₊
  set L := M2 * K + M1
  set r := N * N + 1
  refine ⟨(1 + C2) ^ K * C1 * Real.exp 1 * (L + r).factorial, fun y hy => ?_⟩
  set R := 1 + ‖y‖ with hR
  have hR1 : 1 ≤ R := by have := norm_nonneg y; linarith
  have hR0 : 0 < R := by linarith
  have hpos := Complex.pos_iff.1 (PosDef.det_pos hy)
  set B := (hm y).det.re with hB
  have hB0 : 0 < B := hpos.1
  have hdet : (hm y).det = (B : ℂ) := Complex.ext (by simp [hB]) (by simp [hpos.2.symm])
  have hBle : B ≤ C2 * R ^ M2 := by
    have := h2 y
    rw [eval_detPolynomial, hdet, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0] at this
    exact this
  have hBe : B ^ e ≤ ((1 + C2) * R ^ M2) ^ K := by
    have hRM : 1 ≤ R ^ M2 := one_le_pow₀ hR1
    calc B ^ e ≤ (1 + B) ^ e := Real.rpow_le_rpow hB0.le (by linarith) he.le
      _ ≤ (1 + B) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil e)
      _ = (1 + B) ^ K := Real.rpow_natCast _ _
      _ ≤ ((1 + C2) * R ^ M2) ^ K := pow_le_pow_left₀ (by linarith) (by nlinarith) K
  have hexp : Real.exp (-∑ c, y c c) ≤ Real.exp 1 * Real.exp (-R) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := norm_le_tr y hy
    rw [hR]; linarith
  have hfin : R ^ L * Real.exp (-R) ≤ (L + r).factorial * (R ^ r)⁻¹ := by
    have h := pow_mul_exp_neg_le_factorial (L + r) R hR0.le
    rw [pow_add] at h
    have hr : 0 < R ^ r := pow_pos hR0 r
    rw [le_mul_inv_iff₀ hr]
    calc R ^ L * Real.exp (-R) * R ^ r = R ^ L * R ^ r * Real.exp (-R) := by ring
      _ ≤ _ := h
  have hpow : ((1 + C2) * R ^ M2) ^ K * (C1 * R ^ M1) = (1 + C2) ^ K * C1 * R ^ L := by
    rw [mul_pow, ← pow_mul, pow_add]; ring
  have hrp : (1 + ‖y‖) ^ (-((N * N + 1 : ℕ) : ℝ)) = (R ^ r)⁻¹ := by
    rw [Real.rpow_neg hR0.le, Real.rpow_natCast]
  rw [norm_Fo_eq_of_posDef P s y hy, hrp]
  have hA := h1 y
  calc B ^ e * Real.exp (-∑ c, y c c) * ‖MvPolynomial.eval (fun x => hm y x.1 x.2) P‖
      ≤ ((1 + C2) * R ^ M2) ^ K * (Real.exp 1 * Real.exp (-R)) * (C1 * R ^ M1) := by
        gcongr
    _ = ((1 + C2) ^ K * C1 * Real.exp 1) * (R ^ L * Real.exp (-R)) := by
        linear_combination (Real.exp 1 * Real.exp (-R)) * hpow
    _ ≤ ((1 + C2) ^ K * C1 * Real.exp 1) * ((L + r).factorial * (R ^ r)⁻¹) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.GindikinIntegralSplit
