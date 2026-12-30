import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.PlaneMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem op_subst_ord {τ : Type} {h : ℕ} {a : Fin h → MvPowerSeries τ K}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) {G : MvPowerSeries (Fin h) K} (m : ℕ)
    (hG : ∀ d : Fin h →₀ ℕ, d.degree ≤ m → MvPowerSeries.coeff d G = 0) (e : τ →₀ ℕ) (he : e.degree ≤ m) :
    MvPowerSeries.coeff e (MvPowerSeries.subst a G) = 0 := by
  apply MvPowerSeries.coeff_of_lt_order
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ G.order := MvPowerSeries.nat_le_order fun d hd => hG d (by omega)
  have h2 : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (ha i)
  have h3 := MvPowerSeries.le_order_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) G
  calc (e.degree : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le he
    _ ≤ G.order := h1
    _ = 1 * G.order := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * G.order := mul_le_mul_left h2 _
    _ ≤ _ := h3

theorem pderiv_zero_linearExp (b c : K) : MvPowerSeries.pderiv (R := K) 0 (exM b c) = MvPowerSeries.C b * exM b c := by
  ext e
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul, coeff_linearExp, coeff_linearExp]
  have h3 : ((e 0).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h4 : ((e 0 : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h0 : (e + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 = e 0 + 1 := by simp
  have h1 : (e + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = e 1 := by simp
  rw [h0, h1, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem pderiv_one_linearExp (b c : K) : MvPowerSeries.pderiv (R := K) 1 (exM b c) = MvPowerSeries.C c * exM b c := by
  ext e
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul, coeff_linearExp, coeff_linearExp]
  have h3 : ((e 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h4 : ((e 1 : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h0 : (e + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = e 0 := by simp
  have h1 : (e + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = e 1 + 1 := by simp
  rw [h0, h1, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem toPlane_X_zero : opPsi (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) = PowerSeries.X := by
  simp [opPsi]

theorem op_psi_C (a : K) : opPsi (MvPowerSeries.C a : MvPowerSeries (Fin 2) K) = kC a := by
  simp [opPsi, kC]
  rfl

theorem op_psi_d0 (G : MvPowerSeries (Fin 2) K) :
    opPsi (MvPowerSeries.pderiv (R := K) 0 G) = PowerSeries.derivative (R := PowerSeries K) (opPsi G) := by
  ext i j
  have h1 := op_co_psi (MvPowerSeries.pderiv (R := K) 0 G) i j
  have h2 := op_co_psi G (i + 1) j
  unfold co at h1 h2
  rw [h1, PowerSeries.coeff_derivative, MvPowerSeries.coeff_pderiv,
    show ((i : PowerSeries K) + 1) = PowerSeries.C ((i : K) + 1) by simp, PowerSeries.coeff_mul_C, h2]
  have he : (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 0 1 : Fin 2 →₀ ℕ) =
      Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
    rw [Finsupp.single_add]; abel
  rw [he]
  simp

theorem planeEulerOperator_toPlane (G : MvPowerSeries (Fin 2) K) :
    PlaneEulerOperator (opPsi G) = opPsi (MvPowerSeries.X 0 * MvPowerSeries.pderiv (R := K) 0 G) := by
  rw [map_mul, toPlane_X_zero, op_psi_d0, PlaneEulerOperator]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
