import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open Filter Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground

noncomputable section
namespace GeneralLinearForms.B.euler

def HasAbsLogNormLe (c : ℝ) (w : ℂ) : Prop := ‖w‖ ∈ Set.Icc (Real.exp (-c)) (Real.exp c)
variable {c d : ℝ} {w z : ℂ}

theorem HasAbsLogNormLe.iff : HasAbsLogNormLe c w ↔ w ≠ 0 ∧ |Real.log ‖w‖| ≤ c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have p := (Real.exp_pos _).trans_le h.1
    exact ⟨norm_pos_iff.1 p, abs_le.2 ⟨(Real.le_log_iff_exp_le p).2 h.1, (Real.log_le_iff_le_exp p).2 h.2⟩⟩
  · have p := norm_pos_iff.2 h.1
    exact ⟨(Real.le_log_iff_exp_le p).1 (abs_le.1 h.2).1, (Real.log_le_iff_le_exp p).1 (abs_le.1 h.2).2⟩

theorem HasAbsLogNormLe.mono (h : HasAbsLogNormLe c w) (l : c ≤ d) : HasAbsLogNormLe d w := HasAbsLogNormLe.iff.2 ⟨(HasAbsLogNormLe.iff.1 h).1, (HasAbsLogNormLe.iff.1 h).2.trans l⟩

theorem HasAbsLogNormLe.inv (h : HasAbsLogNormLe c w) : HasAbsLogNormLe c w⁻¹ := by simpa [HasAbsLogNormLe.iff] using h

theorem HasAbsLogNormLe.mul (h : HasAbsLogNormLe c w) (k : HasAbsLogNormLe d z) : HasAbsLogNormLe (c + d) (w * z) := by
  rw [HasAbsLogNormLe.iff] at *
  refine ⟨mul_ne_zero h.1 k.1, ?_⟩
  rw [norm_mul, Real.log_mul (by simpa using h.1) (by simpa using k.1)]
  exact (abs_add_le ..).trans (add_le_add h.2 k.2)

theorem HasAbsLogNormLe.prod {ι : Type} {μ : Multiset ι} {f : ι → ℂ} {D : ℕ} (hc : 0 ≤ c) (hD : μ.card ≤ D) (h : ∀ m ∈ μ, HasAbsLogNormLe c (f m)) : HasAbsLogNormLe (c * D) (μ.map f).prod := by
  refine HasAbsLogNormLe.mono (c := c * μ.card) ?_ (by gcongr)
  clear hD
  induction μ using Multiset.induction_on with
  | empty => simp [HasAbsLogNormLe]
  | cons m μ ih => simpa [mul_add, add_comm] using (h m (by simp)).mul (ih fun x hx => h x (by simp [hx]))

theorem HasAbsLogNormLe.one_sub (h : ‖w‖ ≤ c) (l : c ≤ 1 / 2) : HasAbsLogNormLe (2 * c) (1 - w) := by
  have p := (norm_nonneg w).trans h
  have e := Real.add_one_le_exp (2 * c)
  have a := norm_sub_le 1 w
  have b := norm_sub_norm_le 1 w
  rw [norm_one] at a b
  refine ⟨?_, by linarith⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul (show 1 - c ≤ ‖1 - w‖ by linarith) e (by linarith) (norm_nonneg _)]

theorem in_eul {β : Multiset ℂ} {D : ℕ} (p : Nat.Primes) {s : ℂ} (hD : β.card ≤ D) (h : ∀ z ∈ β, ‖z‖ ≤ 1) (hs : 3 / 2 ≤ s.re) :
    HasAbsLogNormLe (2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) * D) (eulerFactorPolynomial β (((p : ℕ) : ℂ) ^ (-s))) := by
  have p2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  refine HasAbsLogNormLe.prod (by positivity) hD fun z hz => HasAbsLogNormLe.one_sub ?_ ?_
  · rw [norm_mul, norm_natCast_cpow_of_pos p.2.pos]
    exact (mul_le_of_le_one_left (by positivity) (h z hz)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hs))
  · refine (Real.rpow_le_rpow_of_exponent_le (z := -1) (by linarith) (by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]; gcongr

end GeneralLinearForms.B.euler
open GeneralLinearForms.B.euler

theorem GeneralLinearForms.B.s_euler : GeneralLinearForms.B.St_euler := by
  have S : Summable fun p : Nat.Primes => 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := (Nat.Primes.summable_rpow.2 (by norm_num)).mul_left 2
  refine ⟨∑' p : Nat.Primes, 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2) : ℝ), fun A D s h hs => HasAbsLogNormLe.iff.1 ((isClosed_Icc.preimage continuous_norm).mem_of_tendsto (h.euler s (by linarith)) (.of_forall fun T => ?_))⟩
  · refine HasAbsLogNormLe.mono ?_ (mul_le_mul_of_nonneg_right (S.sum_le_tsum T fun _ _ => by positivity) D.cast_nonneg)
    induction T using Finset.induction_on with
    | empty => simp [HasAbsLogNormLe]
    | insert p T hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp, add_mul]
      exact (in_eul p (h.roots p).1 (fun z hz => ((h.roots p).2 z hz).2) hs).inv.mul ih
