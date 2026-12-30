import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.ColumnRecurrence
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.IntegralCubic

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime] {y x : ℂ_[p]} {ρ : FunctionalSequence p}

theorem binomialCoeff_zero_mul_neg_one_pow (h2 : p ≠ 2) (m) : ((bo 0 m : O p) : ℂ_[p]) * (-1) ^ m = legendreDiscConstant _ m := by
  have hq := congrArg (fun x => ((ι x : O p) : ℂ_[p])) (hf_eq h2)
  simp only [map_mul, map_ofNat, map_one] at hq
  change 2 * ((ι (hf p) : O p) : ℂ_[p]) = 1 at hq
  induction m with
  | zero => simp [bo, Ke.binomialTerm_zero, legendreDiscConstant]
  | succ m ih =>
    have e := congrArg (fun x => ((ι x : O p) : ℂ_[p])) (Ke.succ_mul_binomial_succ (hf p) 0 m)
    simp only [map_mul, map_add, map_sub, map_neg, map_natCast, map_one] at e
    push_cast at e
    refine mul_left_cancel₀ (a := (2 * (m + 1) : ℂ_[p])) (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero m)) ?_
    rw [centralCoeff_succ, ← ih, bo, bo]
    linear_combination -2 * (-1) ^ m * e + (-1) ^ m * ((ι (Ke.bz (hf p) 0 m) : O p) : ℂ_[p]) * hq
theorem IsFn.three {Y : O p} (f : IsFn (X * (X - 1) * (X - C Y)) ρ) (m : ℕ) :
    (2 * m + 1) * ((Y : ℂ_[p]) * (Y - 1)) * ρ (m + 1) ((X * (X - 1)) ^ (m + 1)) + 2 * m * (2 * Y - 1) * ρ m ((X * (X - 1)) ^ m) +
      (2 * m - 1) * ρ m ((X * (X - 1)) ^ m * (X - C Y)) = 0 := by
  have e := f.ex' (m + 1) ((X * (X - 1)) ^ (m + 1))
  have a : derivative ((X * (X - 1)) ^ (m + 1) : (O p)[X]) * (X * (X - 1) * (X - C Y)) = (X * (X - 1) * (X - C Y)) *
      (((m + 1 : ℕ) : (O p)[X]) * (((2 : ℕ) : (O p)[X]) * ((X * (X - 1)) ^ m * (X - C Y)) + C (Y + Y - 1) * (X * (X - 1)) ^ m)) := by
    simp only [derivative_pow_succ, derivative_mul, derivative_sub, derivative_X, derivative_one, map_add, map_sub, map_natCast, map_one]
    push_cast; ring
  have b : ((X * (X - 1)) ^ (m + 1) : (O p)[X]) * derivative (X * (X - 1) * (X - C Y)) = (X * (X - 1) * (X - C Y)) *
      (((3 : ℕ) : (O p)[X]) * ((X * (X - 1)) ^ m * (X - C Y)) + ((2 : ℕ) : (O p)[X]) * (C (Y + Y - 1) * (X * (X - 1)) ^ m)) +
      C (Y * (Y - 1)) * (X * (X - 1)) ^ (m + 1) := by
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, map_add, map_sub, map_mul, map_one]
    push_cast; ring
  rw [a, b, f.up, f.nat, f.add, f.nat, f.smul, f.add, f.up, f.add, f.nat, f.nat, f.smul, f.smul] at e
  push_cast at e
  linear_combination -e
theorem transport_coeff_eq_reduction (h2 : p ≠ 2) (g : Gd y) (m : ℕ) (a b : Fin 2) :
    (cf y m).2 a b = sg a b * (legendreDiscConstant _ m * red (LegendreCubic₂ y) b m (X ^ a.1 * (X * (X - 1)) ^ m)) := by
  have c := cubic_condition_legendre_cubic h2 g
  have f := c.fn b
  have s : ∀ m, red (LegendreCubic₂ y) b m ((X * (X - 1)) ^ m * (X - C (toO y))) + y * red (LegendreCubic₂ y) b m ((X * (X - 1)) ^ m) =
      red (LegendreCubic₂ y) b m (X ^ 1 * (X * (X - 1)) ^ m) := fun m => by
    have := f.smul m (toO y) ((X * (X - 1)) ^ m)
    rw [toO_eq g.1.le] at this
    rw [← this, ← f.add]; congr 1; ring
  obtain ⟨u', w', r⟩ := rec_red (y := y) (A := fun m => red (LegendreCubic₂ y) b m ((X * (X - 1)) ^ m))
    (B := fun m => red (LegendreCubic₂ y) b m ((X * (X - 1)) ^ m * (X - C (toO y))))
    (fun m => by rw [← f.up m]; congr 1; rw [LegendreCubic₂]; ring) fun m => by
      have := IsFn.three f m
      rwa [toO_eq g.1.le] at this
  have e := (r.eq g.ne.1 g.ne.2 m).1
  have b0 := c.base 0 b
  have b1 := c.base 1 b
  have d0 : legendreDiscConstant ℂ_[p] 0 = 1 := by simp [legendreDiscConstant]
  simp only [s] at e
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, d0] at e b0 b1
  rw [b0, b1] at e
  obtain ⟨e0, e1⟩ := e
  clear r s b0 b1 f
  fin_cases a <;> fin_cases b <;> simp [sg] at e0 e1 ⊢
  exacts [e0.symm, by rw [e0, neg_neg], e1.symm, e1.symm]
theorem norm_transport_coeff_le (h2 : p ≠ 2) (g : Gd y) (m : ℕ) (a b : Fin 2) : ‖(cf y m).2 a b‖ ≤ (m + 2) ^ 8 := by
  have c := cubic_condition_legendre_cubic h2 g
  have l := (c.fn b).le' c m (X ^ a.1 * (X * (X - 1)) ^ m) (2 * m + 1) (by omega) (by
    have := a.2
    exact (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) (natDegree_pow_le_of_le (m := 2) m (by compute_degree!)))).trans (by omega))
  have k : ∀ a : Fin 2, ‖red (LegendreCubic₂ y) b 0 (X ^ a.1)‖ ≤ 1 := fun a => by rw [c.base]; split_ifs <;> simp
  have k0 := k 0
  have k1 := k 1
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at k0 k1
  have s : ‖(sg a b : ℂ_[p])‖ = 1 := by rw [sg]; split_ifs <;> simp
  rw [transport_coeff_eq_reduction h2 g, ← binomialCoeff_zero_mul_neg_one_pow h2, norm_mul, s, one_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (O.le _)).trans (l.trans ?_)
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have q : (2 : ℝ) ^ 6 ≤ (m + 2) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
  push_cast
  calc _ ≤ 1 * 4 * (2 * (m : ℝ) + 1 + 1) ^ 2 := by gcongr; exact max_le k0 k1
    _ ≤ 2 ^ 6 * (m + 2) ^ 2 := by nlinarith
    _ ≤ (m + 2) ^ 6 * (m + 2) ^ 2 := by gcongr
    _ = _ := by ring
theorem nr_le (g : Gd y) (h : ‖x - y‖ < 1) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x y]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le g.1.le)
theorem transportSeries_eq_transportMatrix (h2 : p ≠ 2) (g : Gd y) (h : ‖x - y‖ < 1) : ShiftMatrix₂ y x = TransportMatrix₃ y x := by
  ext a b
  have e : LegendreCubic₂ x - LegendreCubic₂ y = C (toO y - toO x) * (X * (X - 1)) := by rw [LegendreCubic₂, LegendreCubic₂, C_sub]; ring
  rw [ShiftMatrix₂, sh, TransportMatrix₃, ← tsum_mul_left, e]
  refine tsum_congr fun k => ?_
  rw [transport_coeff_eq_reduction h2 g, ← binomialCoeff_zero_mul_neg_one_pow h2, zero_add, mul_pow (C _), ← C_pow, mul_left_comm (X ^ a.1), ((cubic_condition_legendre_cubic h2 g).fn b).smul]
  push_cast
  rw [toO_eq g.1.le, toO_eq (nr_le g h), ← neg_sub x y, neg_pow]
  ring
theorem good_parameter_of_norm_sub_lt_one (g : Gd y) (h : ‖x - y‖ < 1) : Gd x := by
  have k : ∀ u : ℂ_[p], ‖u‖ = 1 → ‖x - y + u‖ = 1 := fun u e => by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e]; exact h.ne), e, max_eq_right h.le]
  exact ⟨by simpa using k _ g.1, by simpa using k _ g.2⟩
theorem transport_properties_of_cocycle (mul : ∀ (p : ℕ) [Fact p.Prime] (y x x' : ℂ_[p]), p ≠ 2 → Gd y → ‖x - y‖ < 1 → ‖x' - y‖ < 1 → ShiftMatrix₂ x x' * ShiftMatrix₂ y x = ShiftMatrix₂ y x') : TransportMatrixLemma :=
  fun p _ y h2 g => ⟨fun i a b => ⟨norm_transport_coeff_le h2 g i a b, norm_factorial_mul_transport_coeff_le_one h2 g i a b⟩, transportMatrix_self, fun x h => ⟨det_transport_matrix g (norm_transport_coeff_le h2 g) h, fun x' h' => by
    have : ‖x' - x‖ < 1 := by
      rw [← sub_add_sub_cancel x' y x]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h' (norm_sub_rev x y ▸ h))
    rw [← transportSeries_eq_transportMatrix h2 g h, ← transportSeries_eq_transportMatrix h2 g h', ← transportSeries_eq_transportMatrix h2 (good_parameter_of_norm_sub_lt_one g h) this, mul p y x x' h2 g h h']⟩⟩

end MumfordTateTateForms.LG.Sd.K
