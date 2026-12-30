import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.W71.Pn
open PowerSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

def padicBinomialSeries₃ (ι : ℤ_[p] →+* CC) (m : ℤ_[p]) : PowerSeries CC := PowerSeries.mk fun k => ι (Ring.choose m k)

theorem choose_succ (m : ℤ_[p]) (k : ℕ) :
    ((k : ℤ_[p]) + 1) * Ring.choose m (k + 1) = Ring.choose m k * (m - k) := by
  have h := Ring.choose_smul_choose m (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl k), Nat.sub_self, Ring.choose_one_right,
    nsmul_eq_mul] at h
  simpa using h

theorem B_deriv (ι : ℤ_[p] →+* CC) (m : ℤ_[p]) :
    (1 + X) * derivative (R := CC) (padicBinomialSeries₃ ι m) = C (ι m) * padicBinomialSeries₃ ι m := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, add_zero, coeff_derivative]
    simp [padicBinomialSeries₃]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    have h := congrArg ι (choose_succ m (n + 1))
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, Nat.cast_add, Nat.cast_one] at h
    simp only [padicBinomialSeries₃, coeff_mk, Nat.cast_add, Nat.cast_one]
    linear_combination h

theorem binomial_derivative_es (y : CC) : derivative (R := CC) (es y) = C y * es y := by
  ext n
  simp only [es, coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, Nat.factorial_succ, one_div,
    map_inv₀, map_natCast, Nat.cast_mul]
  have h1 : ((n : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem binomial_constantCoeff_es (y : CC) : constantCoeff (es y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [es, coeff_rescale]

theorem eq_of_derivative_eq_C_mul_of_constantCoeff_eq (c : CC) (F G : PowerSeries CC) (hF : derivative (R := CC) F = C c * F)
    (hG : derivative (R := CC) G = C c * G) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  rw [← sub_eq_zero]
  set H := F - G with hH
  have hd : derivative (R := CC) H = C c * H := by rw [hH, map_sub, hF, hG, mul_sub]
  have hc : constantCoeff H = 0 := by rw [hH, map_sub, h0, sub_self]
  ext n
  rw [map_zero]
  induction n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, hc]
  | succ n ih =>
    have := congrArg (coeff n) hd
    rw [coeff_derivative, coeff_C_mul, ih, mul_zero] at this
    have hn : ((n : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    exact (mul_eq_zero.mp this).resolve_right hn

theorem hasSubst_es_sub_one (y : CC) : HasSubst (es y - 1) :=
  HasSubst.of_constantCoeff_zero' (by rw [map_sub, binomial_constantCoeff_es, map_one, sub_self])

theorem binomialSeries_subst_es_sub_one (ι : ℤ_[p] →+* CC) (m : ℤ_[p]) (y : CC) :
    (padicBinomialSeries₃ ι m).subst (es y - 1) = es (ι m * y) := by
  have hs := hasSubst_es_sub_one y
  apply eq_of_derivative_eq_C_mul_of_constantCoeff_eq (ι m * y)
  · rw [derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero, binomial_derivative_es]
    have h1 : es y * ((derivative (R := CC) (padicBinomialSeries₃ ι m)).subst (es y - 1)) = C (ι m) * (padicBinomialSeries₃ ι m).subst (es y - 1) := by
      have := congrArg (fun f => f.subst (es y - 1)) (B_deriv ι m)
      rw [subst_mul hs, subst_mul hs, subst_add hs, subst_X hs] at this
      rw [show (1 : PowerSeries CC).subst (es y - 1) = 1 by
        rw [← map_one (C (R := CC)), subst_C]; rfl] at this
      rw [show (C (ι m)).subst (es y - 1) = C (ι m) by rw [subst_C]; rfl] at this
      rw [← this]; ring
    rw [map_mul]
    linear_combination (C y) * h1
  · rw [binomial_derivative_es]
  · rw [binomial_constantCoeff_es]
    have e : padicBinomialSeries₃ ι m = (padicBinomialSeries₃ ι m - 1) + 1 := by ring
    have h0 : constantCoeff (padicBinomialSeries₃ ι m - 1) = 0 := by
      rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]
      simp [padicBinomialSeries₃]
    have ha0 : MvPowerSeries.constantCoeff (es y - 1) = 0 := by
      change constantCoeff (es y - 1) = 0
      rw [map_sub, binomial_constantCoeff_es, map_one, sub_self]
    have hz : constantCoeff ((padicBinomialSeries₃ ι m - 1).subst (es y - 1)) = 0 :=
      constantCoeff_subst_eq_zero ha0 _ h0
    rw [e, subst_add hs, map_add, hz, zero_add]
    rw [show (1 : PowerSeries CC).subst (es y - 1) = 1 by
        rw [← map_one (C (R := CC)), subst_C]; rfl, map_one]

end
end AbsoluteGrothendieck.W71.Pn
