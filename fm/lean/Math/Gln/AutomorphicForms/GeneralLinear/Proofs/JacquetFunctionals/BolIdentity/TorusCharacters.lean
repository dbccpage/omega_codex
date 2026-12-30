import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.RankOneFactorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {n : ℕ}

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex
theorem cc_id (x : ℂ) : cc x = x := by
  unfold cc; apply Complex.ext <;> simp

theorem lmd (t : ℂ) : ((Real.log (md t) : ℝ) : ℂ) = 2 * (Real.log ‖t‖ : ℝ) := by
  unfold md; rw [dd2, Real.log_pow]; push_cast; ring

theorem ch_eq_phase_pow_mul_exp_log_norm (x : CharacterEntry) (t : ℂˣ) : ch x t = ((t : ℂ) / ‖(t : ℂ)‖) ^ x.1 * exp (x.2 * (2 * (Real.log ‖(t : ℂ)‖ : ℝ))) := by
  unfold ArchimedeanWhittaker.ch; rw [cc_id, lmd]
theorem mp_form (t s : ℂ) : mp t s = exp (s * (2 * (Real.log ‖t‖ : ℝ))) := by
  unfold mp; rw [lmd]

theorem nrm_ne (t : ℂˣ) : ((‖(t : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
  simpa using t.ne_zero
theorem units_div_norm_ne_zero (t : ℂˣ) : (t : ℂ) / ‖(t : ℂ)‖ ≠ 0 := div_ne_zero t.ne_zero (nrm_ne t)
theorem exp_log_norm_units (t : ℂˣ) : exp ((Real.log ‖(t : ℂ)‖ : ℝ)) = ‖(t : ℂ)‖ := by
  rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 t.ne_zero)]

theorem complexChar_ne_zero (x : CharacterEntry) (t : ℂˣ) : ch x t ≠ 0 := by
  rw [ch_eq_phase_pow_mul_exp_log_norm]; exact mul_ne_zero (zpow_ne_zero _ (units_div_norm_ne_zero t)) (exp_ne_zero _)
theorem mp_ne (t s : ℂ) : mp t s ≠ 0 := exp_ne_zero _
theorem complexChar_add (x y : CharacterEntry) (t : ℂˣ) : ch (x + y) t = ch x t * ch y t := by
  simp only [ch_eq_phase_pow_mul_exp_log_norm, Prod.fst_add, Prod.snd_add]
  rw [zpow_add₀ (units_div_norm_ne_zero t), add_mul, Complex.exp_add]; ring
theorem complexChar_zero (t : ℂˣ) : ch 0 t = 1 := by simp [ch_eq_phase_pow_mul_exp_log_norm]
theorem complexChar_one (x : CharacterEntry) : ch x (1 : ℂˣ) = 1 := by simp [ch_eq_phase_pow_mul_exp_log_norm]
theorem mp_one (s : ℂ) : mp (1 : ℂ) s = 1 := by simp [mp_form]
theorem mp_add (t s s' : ℂ) : mp t (s + s') = mp t s * mp t s' := by
  simp only [mp_form]; rw [add_mul, Complex.exp_add]
theorem complexChar_inv₃ (x : CharacterEntry) (t : ℂˣ) : ch x t⁻¹ = (ch x t)⁻¹ := by
  simp only [ch_eq_phase_pow_mul_exp_log_norm, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]
  rw [mul_inv, ← Complex.exp_neg, ← _root_.inv_zpow]
  congr 2
  · push_cast; rw [inv_div, inv_div_inv]
  · push_cast; ring
theorem mp_inv (t : ℂˣ) (s : ℂ) : mp ((t⁻¹ : ℂˣ) : ℂ) s = (mp (t : ℂ) s)⁻¹ := by
  simp only [mp_form, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]
  rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem nsq (t : ℂ) : ((‖t‖ : ℝ) : ℂ) ^ 2 = t * conj t := by rw [Complex.mul_conj']

theorem key1 (x : CharacterEntry) (k' : ℕ) (hx : x.2 = (k' : ℂ) + 1 + x.1 / 2) (d : ℂˣ) : ch x d * mp (d : ℂ) (-1) = (d : ℂ) ^ x.1 * ((d : ℂ) * conj (d : ℂ)) ^ k' := by
  rw [ch_eq_phase_pow_mul_exp_log_norm, mp_form, mul_assoc, ← Complex.exp_add, hx]
  have e : ((k' : ℂ) + 1 + x.1 / 2) * (2 * (Real.log ‖(d : ℂ)‖ : ℝ)) + -1 * (2 * (Real.log ‖(d : ℂ)‖ : ℝ)) = ((2 * k' + x.1 : ℤ) : ℂ) * (Real.log ‖(d : ℂ)‖ : ℝ) := by
    push_cast; ring
  rw [e, Complex.exp_int_mul, exp_log_norm_units, zpow_add₀ (nrm_ne d), div_zpow, ← nsq, ← pow_mul]
  have : ((‖(d : ℂ)‖ : ℝ) : ℂ) ^ (2 * (k' : ℤ)) = ((‖(d : ℂ)‖ : ℝ) : ℂ) ^ (2 * k') := by
    rw [← zpow_natCast]; congr 1
  rw [this]
  have h0 := zpow_ne_zero x.1 (nrm_ne d)
  field_simp

theorem key2 (k : ℕ) (t : ℂˣ) : ch (-(k : ℤ), (k : ℂ) / 2) t = conj (t : ℂ) ^ k := by
  rw [ch_eq_phase_pow_mul_exp_log_norm]
  have e : ((k : ℂ) / 2) * (2 * (Real.log ‖(t : ℂ)‖ : ℝ)) = (k : ℂ) * (Real.log ‖(t : ℂ)‖ : ℝ) := by ring
  simp only []
  rw [e, Complex.exp_nat_mul, exp_log_norm_units, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, inv_div]
  congr 1
  have := nsq (t : ℂ)
  have h0 := t.ne_zero
  field_simp
  rw [← this]

theorem key3 (k : ℕ) (t : ℂˣ) : ch ((k : ℤ), -(k : ℂ) / 2) t = (conj (t : ℂ) ^ k)⁻¹ := by
  have h := complexChar_add (-(k : ℤ), (k : ℂ) / 2) ((k : ℤ), -(k : ℂ) / 2) t
  have e : ((-(k : ℤ), (k : ℂ) / 2) : CharacterEntry) + ((k : ℤ), -(k : ℂ) / 2) = 0 := by
    ext <;> simp; ring
  rw [e, complexChar_zero, key2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

def normalisedTorusCharacter (n : ℕ) (L : List CharacterEntry) (t : Fin n → ℂˣ) : ℂ := ∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)

theorem diagonalCharacter_one (L : List CharacterEntry) : normalisedTorusCharacter n L (fun _ => 1) = 1 := by
  unfold normalisedTorusCharacter; simp [complexChar_one, mp_one]

theorem torusChar_coroot_eq_zpow_mul_normSq_pow {p q : Fin n} (hpq : p.val + 1 = q.val) (L : List CharacterEntry) (k' : ℕ) (hL : rB ℂ (L.getD q 0) - rB ℂ (L.getD p 0) = ((k' + 1 : ℕ) : ℂ)) (d : ℂˣ) :
    normalisedTorusCharacter n L (tt p q d) = (d : ℂ) ^ ((L.getD q 0).1 - (L.getD p 0).1) * ((d : ℂ) * conj (d : ℂ)) ^ k' := by
  have hne : p ≠ q := by intro e; rw [e] at hpq; omega
  unfold normalisedTorusCharacter
  rw [Finset.prod_eq_mul p q hne (fun c _ hc => by simp [tt, hc.1, hc.2, complexChar_one, mp_one]) (by simp) (by simp)]
  simp only [tt, if_true, if_neg hne.symm]
  rw [complexChar_inv₃, mp_inv]
  have hx : (L.getD q 0 - L.getD p 0).2 = (k' : ℂ) + 1 + (L.getD q 0 - L.getD p 0).1 / 2 := by
    unfold rB at hL; rw [dd2] at hL
    simp only [Prod.snd_sub, Prod.fst_sub]; push_cast at hL ⊢
    linear_combination hL
  have h1 := key1 (L.getD q 0 - L.getD p 0) k' hx d
  have h2 : ch (L.getD q 0) d = ch (L.getD p 0) d * ch (L.getD q 0 - L.getD p 0) d := by
    rw [← complexChar_add]; congr 1; abel
  have h3 : mp (d : ℂ) (((n : ℂ) - 1) / 2 - q.val) = mp (d : ℂ) (((n : ℂ) - 1) / 2 - p.val) * mp (d : ℂ) (-1) := by
    rw [← mp_add, ← hpq]; congr 1; push_cast; ring
  rw [h2, h3, ← Prod.fst_sub, ← h1]
  have a1 := complexChar_ne_zero (L.getD p 0) d
  have a2 := mp_ne (d : ℂ) (((n : ℂ) - 1) / 2 - p.val)
  have : ∀ A M X Y : ℂ, A ≠ 0 → M ≠ 0 → A⁻¹ * M⁻¹ * (A * X * (M * Y)) = X * Y := by
    intro A M X Y hA hM; field_simp
  exact this _ _ _ _ a1 a2

theorem adjustedList_getD (p q : Fin n) (k : ℕ) (L : List CharacterEntry) (i : Fin n) :
    (adL n p q k L).getD i 0 = L.getD i 0 + if i = p then (-(k : ℤ), (k : ℂ) / 2) else if i = q then ((k : ℤ), -(k : ℂ) / 2) else 0 := by
  unfold adL
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem torusChar_adjustedList {p q : Fin n} (hne : p ≠ q) (k : ℕ) (L : List CharacterEntry) (t : Fin n → ℂˣ) :
    normalisedTorusCharacter n (adL n p q k L) t = normalisedTorusCharacter n L t * conj ((t p : ℂ) / (t q : ℂ)) ^ k := by
  unfold normalisedTorusCharacter
  have e : ∀ i : Fin n, ch ((adL n p q k L).getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) =
      (ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * ch (if i = p then (-(k : ℤ), (k : ℂ) / 2) else if i = q then ((k : ℤ), -(k : ℂ) / 2) else 0) (t i) := by
    intro i; rw [adjustedList_getD, complexChar_add]; ring
  simp only [e]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_mul p q hne (fun c _ hc => by simp [hc.1, hc.2, complexChar_zero]) (by simp) (by simp)]
  simp only [if_true, if_neg hne.symm]
  rw [key2, key3, map_div₀, div_pow, div_eq_mul_inv]

end GeneralLinearForms.Proofs₂.BolIdentity
