import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.VeluSum
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.MoebiusAction

open Complex Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw

def hz : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![1, 1], ![1, 0], ![0, 1]]
theorem th_half0 {τ : ℂ} (h : 0 < τ.im) (i) : thS τ i ((hz i 0 * thP τ 0 + hz i 1 * thP τ 1) / 2) = 0 := by
  have ω := thetaPeriod_ne_zero h
  refine mul_eq_zero_of_right _ ?_
  rw [show (hz i 0 * thP τ 0 + hz i 1 * thP τ 1) / 2 / thW τ = (hz i 0 + hz i 1 * τ) / 2 by simp only [thP, Matrix.cons_val]; field_simp]
  fin_cases i
  · simpa [hz] using (jacobiTheta_vanishing_at_zero (τ := τ)).1
  · have a := (jacobiTheta_quasi_periodic (τ := τ) 1 (-((1 + τ) / 2) + 1)).2
    rw [(jacobiTheta_quasi_periodic _ _).1, jacobiTheta_neg, show -((1 + τ) / 2) + 1 + τ = (1 + τ) / 2 by ring,
      show -(2 * Real.pi * I * (-((1 + τ) / 2) + 1) + Real.pi * I * τ) = -(Real.pi * I) by ring, exp_neg, exp_pi_mul_I] at a
    simp [hz] at a ⊢; linear_combination a / 2
  · have a := (jacobiTheta_quasi_periodic (τ := τ) 2 (-(1 / 2))).1
    rw [jacobiTheta_neg, show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at a
    simp [hz] at a ⊢; linear_combination a / 2
  · have a := (jacobiTheta_quasi_periodic (τ := τ) 3 (-(τ / 2))).2
    rw [jacobiTheta_neg, show -(τ / 2) + τ = τ / 2 by ring, show -(2 * Real.pi * I * -(τ / 2) + Real.pi * I * τ) = 0 by ring] at a
    simp [hz] at a ⊢; linear_combination a / 2
theorem sigmaAdditionTerm_diag_smul_right (t e : ℂ) (v w : Fin 4 → ℂ) (i) : fiT t v (fun j => e * w j) i i = e ^ 2 * fiT t v w i i := by simp only [fiT, sigmaMonomial]; ring
theorem sigmaAdditionTerm_diag (t : ℂ) (v w : Fin 4 → ℂ) (i) : fiT t v w i i = if i = 0 then v 0 ^ 2 * w 1 ^ 2 - v 1 ^ 2 * w 0 ^ 2 else
    v i ^ 2 * w i ^ 2 + sigmaCoefficientMatrix t i i * (v 0 ^ 2 * w 0 ^ 2) := by
  fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] <;> ring
theorem sigmaCoefficientMatrix_diag (t : ℂ) {i i' i'' : Fin 4} (n : [0, i, i', i''].Nodup) : sigmaCoefficientMatrix t i' i' = (rt t i - rt t i') * (rt t i' - rt t i'') := by
  fin_cases i <;> fin_cases i' <;> fin_cases i'' <;> first | exact absurd n (by decide) | (simp [sigmaCoefficientMatrix, rt]; done) | (simp [sigmaCoefficientMatrix, rt]; ring)

theorem velu_isogeny : VeluIsogenyStatement := fun n g m π τ h hn ⟨d, km⟩ pr => by
  have d0 : 0 < g.det := by rw [d]; positivity
  have h' := mob_mem d0 h
  have S := th_sig (τ := τ 0) h
  have S' := th_sig (τ := moebiusAction₄ g τ 0) h'
  have N0 : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP := fun a => (am_row (g := g) h a).1
  have hE := fun a => (am_row (g := g) h a).2
  have dt := am_det d0 h
  have p0 : π 0 = 0 := by
    have k : ∀ x, 0 = hv x → x = 0 := by decide
    exact k _ ((Matrix.mulVec_zero _).symm.trans ((congrArg _ (by decide)).trans (pr 0)))
  have pn : ∀ i ≠ 0, π i ≠ 0 := fun i a b => a (π.injective (b.trans p0.symm))
  simp only [automorphy_zero_one_eq_zero d0 h, zero_mul, add_zero] at hP
  have Y : (fun (k : ℕ) (i : Fin 4) => Φ₃.Y (2 * n + 1) ((k + 1) • m) i τ) = fun k i => fiW (thS (τ 0)) (fiL (thP (τ 0)) _ m) (fiL (thE (τ 0)) _ m) (k + 1) i :=
    funext₂ fun k i => raw_Y_nsmul_eq thFam (2 * n + 1) m (k + 1) i τ
  rw [Y]
  rw [d] at dt
  have o := th_half0 h
  have o' := th_half0 h'
  have hc0 : ∀ j : ℕ, j ≤ 2 * n → thS (τ 0) 0 (j * fiL (thP (τ 0)) (2 * n + 1) m) = 0 → j = 0 := fun j a b => by
    rcases hn with rfl | hn
    · omega
    by_contra c
    exact S.W_ne hn.1 ⟨n, rfl⟩ hn.2 (j := j) (fun k => by have := Nat.le_of_dvd (by omega) k; omega) 0 (mul_eq_zero_of_right _ b)
  obtain ⟨x, hx⟩ := km 0
  obtain ⟨y, hy⟩ := km 1
  rw [mv2] at hx hy
  have hL : PeriodChangeMatrix g τ 0 0 * fiL (thP (τ 0)) (2 * n + 1) m = (8 * x : ℤ) * thP (moebiusAction₄ g τ 0) 0 + (8 * y : ℤ) * thP (moebiusAction₄ g τ 0) 1 := by
    have hx := congrArg ((↑) : ℤ → ℂ) hx
    have hy := congrArg ((↑) : ℤ → ℂ) hy
    rw [fiL, ← mul_div_assoc, div_eq_iff N0]
    push_cast at hx hy ⊢
    linear_combination 8 * m 0 * hP 0 + 8 * m 1 * hP 1 + 8 * thP (moebiusAction₄ g τ 0) 0 * hx + 8 * thP (moebiusAction₄ g τ 0) 1 * hy
  generalize fiL (thP (τ 0)) (2 * n + 1) m = c at *
  generalize fiL (thE (τ 0)) (2 * n + 1) m = ec
  have oo : ∀ i, thS (moebiusAction₄ g τ 0) (π i) (PeriodChangeMatrix g τ 0 0 * ((hz i 0 * thP (τ 0) 0 + hz i 1 * thP (τ 0) 1) / 2)) = 0 := fun i => by
    have z : ∀ i a, (hz i a : ZMod 2) = hv i a := by decide
    have k : ∀ a, ∃ r : ℤ, (g a 0 * hz i 0 + g a 1 * hz i 1 : ℂ) - hz (π i) a = 2 * r := fun a => by
      obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g a 0 * hz i 0 + g a 1 * hz i 1 - hz (π i) a) 2).1 (by
        push_cast; rw [z, z, z, ← pr i, sub_eq_zero]; exact (Fin.sum_univ_two fun j => (g a j : ZMod 2) * hv i j).symm)
      exact ⟨r, by exact_mod_cast hr⟩
    obtain ⟨r, hr⟩ := k 0
    obtain ⟨r', hr'⟩ := k 1
    convert sigma_add_period_eq_zero S' (o' (π i)) r r' using 2
    linear_combination (hz i 0 * hP 0 + hz i 1 * hP 1 + thP (moebiusAction₄ g τ 0) 0 * hr + thP (moebiusAction₄ g τ 0) 1 * hr') / 2
  have V := fun i => velu S S' (β := PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 / 2) (n := n) (u := g 0) (v := g 1) hP (fun a => by
      push_cast at dt; linear_combination thE (τ 0) a * dt - PeriodChangeMatrix g τ 0 0 * hE a) (fun j a b => by
      obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
      · exact_mod_cast hc0 j (by have := abs_le.1 a; omega) (by simpa using b)
      · simpa using hc0 j (by have := abs_le.1 a; omega) (by simpa [S.odd] using b)) hL (o i) (oo i)
  have ne : ∀ k < n, ∀ i, fiW (thS (τ 0)) c ec (k + 1) i ≠ 0 := fun k a i => mul_ne_zero (exp_ne_zero _) fun b => by
    have := hc0 (k + 1 + (k + 1)) (by omega) (by rw [Nat.cast_add, add_mul]; exact sigma_double_eq_zero S b)
    omega
  have z0 : (fun i => thS (τ 0) i 0) = ![0, 1, 1, 1] := by
    funext i; fin_cases i
    exacts [S.s00, S.o1, S.o2, S.o3]
  have mp : ∀ i z, (∏ k ∈ range n, fiT (thT (τ 0)) ![0, 1, 1, 1] (fiW (thS (τ 0)) c ec (k + 1)) i i) * thS (moebiusAction₄ g τ 0) (π i) (PeriodChangeMatrix g τ 0 0 * z) =
      ![PeriodChangeMatrix g τ 0 0, 1, 1, 1] i * exp (PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 / 2 * z ^ 2) * thS (τ 0) i z *
        ∏ k ∈ range n, fiT (thT (τ 0)) (thS (τ 0) · z) (fiW (thS (τ 0)) c ec (k + 1)) i i := fun i z => by
    obtain ⟨C, e⟩ := V i
    have an := S.an i
    have k : C * ∏ k ∈ range n, (thS (τ 0) i (0 + (k + 1) * c) * thS (τ 0) i (0 - (k + 1) * c)) = ![PeriodChangeMatrix g τ 0 0, 1, 1, 1] i := by
      rcases eq_or_ne i 0 with rfl | hi
      · have d1 : HasDerivAt (fun z => thS (moebiusAction₄ g τ 0) 0 (PeriodChangeMatrix g τ 0 0 * z)) (PeriodChangeMatrix g τ 0 0) 0 := by
          simpa [S'.one.1] using hasDerivAt_comp_const_mul_complex (S'.an 0 (PeriodChangeMatrix g τ 0 0 * 0)).hasDerivAt
        have d2 := (an 0).hasDerivAt.mul (show DifferentiableAt ℂ (fun z => C * exp (PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 / 2 * z ^ 2) *
          ∏ k ∈ range n, (thS (τ 0) 0 (z + (k + 1) * c) * thS (τ 0) 0 (z - (k + 1) * c))) 0 by fun_prop).hasDerivAt
        rw [p0] at e
        have := d2.unique (by convert d1 using 1; funext z; rw [e, Pi.mul_apply]; ring)
        simpa [S.one.1, S.s00] using this
      · have := e 0
        obtain ⟨i', q⟩ := Fin.exists_succ_eq.2 (pn i hi)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
        rw [← q, mul_zero, S'.one.2, S.one.2, sq, mul_zero, mul_zero, exp_zero, mul_one, mul_one] at this
        rw [← this]; fin_cases i <;> rfl
    simp only [S.add, z0] at e k
    unfold fiW
    simp only [sigmaAdditionTerm_diag_smul_right, prod_mul_distrib, Nat.cast_succ]
    rw [e, ← k]; ring
  refine ⟨ne, mp, fun i hi => ?_, fun i i' i'' nd => ?_⟩
  · obtain ⟨C, e⟩ := V i
    rw [velu_sum_formula S S' hi (pn i hi) e, mul_div_cancel₀ _ two_ne_zero]
    refine congrArg _ (congrArg _ (sum_congr rfl fun k _ => ?_))
    simp only [fiW, Nat.cast_succ, mul_pow, mul_left_comm _ (exp _ ^ 2), ← mul_add]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (exp_ne_zero _))]
  · have ⟨a, b, c'⟩ : i ≠ 0 ∧ i' ≠ 0 ∧ i'' ≠ 0 := by simp at nd; tauto
    have o := o i
    have oo := oo i
    generalize (_ / 2 : ℂ) = ω at o oo
    have q : ∀ k, ∀ i ≠ 0, fiW (thS (τ 0)) c ec k i ^ 2 = fiW (thS (τ 0)) c ec k 1 ^ 2 - rt (thT (τ 0)) i * fiW (thS (τ 0)) c ec k 0 ^ 2 := fun k i a => by
      simp only [fiW, mul_pow, sigma_sq_eq_sub_root_mul_sq S a]; ring
    have q1 := sigma_sq_eq_sub_root_mul_sq S a ω
    have q2 := sigma_sq_eq_sub_root_mul_sq S b ω
    have q3 := sigma_sq_eq_sub_root_mul_sq S' (pn i a) (PeriodChangeMatrix g τ 0 0 * ω)
    have q4 := sigma_sq_eq_sub_root_mul_sq S' (pn i' b) (PeriodChangeMatrix g τ 0 0 * ω)
    rw [o] at q1; rw [oo] at q3
    have m0 := mp 0 ω
    have m1 := mp i' ω
    have u : ∀ x : ℂ, ![x, 1, 1, 1] i' = 1 := fun x => by revert b; fin_cases i' <;> simp
    generalize fiW (thS (τ 0)) c ec = w at *
    rw [p0, prod_congr rfl (g := fun k => -1 * w (k + 1) 0 ^ 2) fun k _ => by simp [sigmaAdditionTerm_diag],
      prod_congr rfl (f := fun k => fiT _ _ _ _ _) (g := fun k => thS (τ 0) 0 ω ^ 2 * w (k + 1) i ^ 2) fun k _ => by
        rw [sigmaAdditionTerm_diag, if_pos rfl, q _ i a]; linear_combination w (k + 1) 0 ^ 2 * q1] at m0
    rw [u, prod_congr rfl (g := fun k => w (k + 1) i' ^ 2) fun k _ => by simp [sigmaAdditionTerm_diag, b, u],
      prod_congr rfl (f := fun k => fiT _ _ _ _ _) (g := fun k => -1 * ((rt (thT (τ 0)) i' - rt (thT (τ 0)) i) * (thS (τ 0) 0 ω ^ 2 * w (k + 1) i'' ^ 2))) fun k _ => by
        rw [sigmaAdditionTerm_diag, if_neg b, sigmaCoefficientMatrix_diag _ nd, q _ i'' c', q2, q _ i' b]
        linear_combination -(w (k + 1) 1 ^ 2 - rt (thT (τ 0)) i' * w (k + 1) 0 ^ 2) * q1] at m1
    simp only [prod_mul_distrib, prod_const, card_range, prod_pow, mul_pow, Matrix.cons_val, pow_succ _ (2 * n), pow_mul' _ 2 n] at m0 m1 ⊢
    have s0 := sigma_zero_ne_zero_of_sigma_eq_zero S a o
    have sg : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
    refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (exp_ne_zero (PeriodChangeMatrix g τ 1 0 * PeriodChangeMatrix g τ 0 0 / 2 * ω ^ 2)) s0) (pow_ne_zero n (pow_ne_zero 2 s0)))) ?_
    have m0 := congrArg (· ^ 2) m0
    have m1 := congrArg (· ^ 2) m1
    simp only [mul_pow, sg] at m0 m1 ⊢
    rw [show thS (moebiusAction₄ g τ 0) (π i') (PeriodChangeMatrix g τ 0 0 * ω) ^ 2 = -(rt (thT (moebiusAction₄ g τ 0)) (π i') - rt (thT (moebiusAction₄ g τ 0)) (π i)) * thS (moebiusAction₄ g τ 0) 0 (PeriodChangeMatrix g τ 0 0 * ω) ^ 2 by
      linear_combination q4 - q3, show thS (τ 0) i' ω ^ 2 = -(rt (thT (τ 0)) i' - rt (thT (τ 0)) i) * thS (τ 0) 0 ω ^ 2 by linear_combination q2 - q1] at m1
    generalize rt (thT (moebiusAction₄ g τ 0)) (π i') - rt (thT (moebiusAction₄ g τ 0)) (π i) = D' at *
    generalize rt (thT (τ 0)) i' - rt (thT (τ 0)) i = D at *
    linear_combination -(∏ k ∈ range n, w (k + 1) 0) ^ 4 * m1 - D' * (∏ k ∈ range n, w (k + 1) i') ^ 4 * m0

end MumfordTateTateForms.LG.Sd
