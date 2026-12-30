import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def opL (b c : K) : MvPowerSeries (Fin 2) K := MvPowerSeries.C b * MvPowerSeries.X 0 + MvPowerSeries.C c * MvPowerSeries.X 1

theorem coeff_scaledExp (t : K) (n : ℕ) : PowerSeries.coeff n (es t) = t ^ n / (n.factorial : K) := by
  rw [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem coeff_linearExp (b c : K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (exM b c) = b ^ e 0 / ((e 0).factorial : K) * (c ^ e 1 / ((e 1).factorial : K)) := rfl

theorem op_L_const (b c : K) : MvPowerSeries.constantCoeff (opL b c) = 0 := by
  simp [opL]

theorem op_L_hs (b c : K) : MvPowerSeries.HasSubst (fun _ : Unit => opL b c) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => op_L_const b c

theorem op_prod_unit {R : Type} [CommSemiring R] (L : R) (d : Unit →₀ ℕ) : (d.prod fun _ k => L ^ k) = L ^ d () := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem op_phi (b c t : K) :
    MvPowerSeries.subst (fun _ : Unit => opL b c) (es t : PowerSeries K) = exM (t * b) (t * c) := by
  ext e
  rw [MvPowerSeries.coeff_subst (op_L_hs b c), finsum_eq_single _ (Finsupp.single () (e 0 + e 1))]
  · rw [op_prod_unit, Finsupp.single_eq_same, opL, op_lin_pow, if_pos rfl, coeff_linearExp,
      show MvPowerSeries.coeff (Finsupp.single () (e 0 + e 1)) (es t) = PowerSeries.coeff (e 0 + e 1) (es t) from rfl,
      coeff_scaledExp, smul_eq_mul]
    have h1 : (e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial = (e 0 + e 1).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial (e 1) (e 0)
      rw [add_comm (e 1)] at this
      rw [← this]; ring
    have h2 : ((e 0 + e 1).choose (e 0) : K) * (e 0).factorial * (e 1).factorial = (e 0 + e 1).factorial := by
      exact_mod_cast h1
    have h5 : ((e 0 + e 1).choose (e 0) : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h3 : ((e 0).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h4 : ((e 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [← h2]
    field_simp
    ring
  · intro d hd
    rw [op_prod_unit, opL, op_lin_pow, if_neg, smul_zero]
    intro h
    apply hd
    ext
    simp [h]

theorem op_ex_eq (b c : K) : ex b c = PowerSeries.map (PowerSeries.C (R := K)) (es b) * PowerSeries.C (es c) := by
  ext1 i
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, coeff_scaledExp]
  simp [ex, PowerSeries.coeff_mk]

theorem op_ex_mul (b c b' c' : K) : ex b c * ex b' c' = ex (b + b') (c + c') := by
  rw [op_ex_eq, op_ex_eq, op_ex_eq, expSeries_add₅, expSeries_add₅, map_mul, map_mul]
  ring

theorem toPlane_linearExp (b c : K) : opPsi (exM b c) = ex b c := by
  ext i j
  rw [show PowerSeries.coeff j (PowerSeries.coeff i (opPsi (exM b c))) = co (opPsi (exM b c)) i j from rfl,
    op_co_psi, coeff_linearExp]
  simp [ex, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, coeff_scaledExp]

theorem linearExp_mul_linearExp (b c b' c' : K) : exM b c * exM b' c' = exM (b + b') (c + c') :=
  op_psi_inj (by rw [map_mul, toPlane_linearExp, toPlane_linearExp, toPlane_linearExp, op_ex_mul])

theorem constantCoeff_linearExp (b c : K) : MvPowerSeries.constantCoeff (exM b c) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_linearExp]
  simp

theorem hasSubst_linearExp_sub_one {h : ℕ} (b c : Fin h → K) : MvPowerSeries.HasSubst (fun i => exM (b i) (c i) - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by rw [map_sub, constantCoeff_linearExp, map_one, sub_self]

theorem linearExp_zero_zero : exM (0 : K) 0 = 1 := by
  ext e
  rw [coeff_linearExp, MvPowerSeries.coeff_one]
  by_cases he : e = 0
  · simp [he]
  · rw [if_neg he]
    have : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply he
      ext k; fin_cases k <;> simp [hc.1, hc.2]
    rcases this with h | h <;> simp [zero_pow h]

theorem prod_linearExp {ι : Type} (s : Finset ι) (b c : ι → K) :
    ∏ i ∈ s, exM (b i) (c i) = exM (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearExp_zero_zero]
  | insert x s hx ih => rw [Finset.prod_insert hx, ih, linearExp_mul_linearExp, Finset.sum_insert hx, Finset.sum_insert hx]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
