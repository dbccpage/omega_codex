import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.LinearParts

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.MultivariableSenOperator.Leaf MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem constantCoeff_C_mul_log (c : Cp) (j : Fin S.g) : constantCoeff (C c * D.l j : S.PS) = 0 := by
  rw [map_mul, constantCoeff_formalLog₂ D, mul_zero]

theorem hasSubst_C_mul_log (c : Cp) : HasSubst (fun j : Fin S.g => (C c * D.l j : S.PS)) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_C_mul_log D c)

theorem constantCoeff_mulByPrime (i : Fin S.g) : constantCoeff (D.pp i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_C_mul_log D _) (constantCoeff_C_mul_log D _) (D.inverse_constantCoeff i)

theorem hasSubst_mulByPrime : HasSubst D.pp := hasSubst_of_constantCoeff_zero (constantCoeff_mulByPrime D)

theorem subst_pSeries_curveLog (j : Fin S.g) : subst D.pp (D.l j) = (C (p : Cp) * D.l j : S.PS) := by
  show subst (fun i => subst (fun j : Fin S.g => (C (p : Cp) * D.l j : S.PS)) (D.li i)) (D.l j) = _
  rw [← subst_comp_subst_apply (hasSubst_curveLogInv D) (hasSubst_C_mul_log D _), D.subst_inverse_left, subst_X (hasSubst_C_mul_log D _)]

theorem constantCoeff_pderiv_C_mul (c : Cp) (f : S.PS) (j : Fin S.g) :
    constantCoeff (pderiv (R := Cp) j (C c * f)) = c * constantCoeff (pderiv (R := Cp) j f) := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul, constantCoeff_C]

theorem coeff_single_pSeries (i j : Fin S.g) :
    coeff (Finsupp.single j 1) (D.pp i) = if i = j then (p : Cp) else 0 := by
  have key := cc_pderiv_subst (constantCoeff_formalLog₂ D) (D.li i) j
  rw [D.subst_inverse_right] at key
  rw [coeff_single_eq_constantCoeff_pderiv, FormalLogarithmData.pp, cc_pderiv_subst (constantCoeff_C_mul_log D _)]
  simp_rw [constantCoeff_pderiv_C_mul (S := S)]
  have : ∀ k : Fin S.g, constantCoeff (pderiv (R := Cp) k (D.li i)) *
      ((p : Cp) * constantCoeff (pderiv (R := Cp) j (D.l k))) = (p : Cp) *
      (constantCoeff (pderiv (R := Cp) k (D.li i)) * constantCoeff (pderiv (R := Cp) j (D.l k))) :=
    fun k => by ring
  simp_rw [this, ← Finset.mul_sum, ← key]
  by_cases h : i = j
  · subst h; rw [pderiv_X_self, map_one, mul_one, if_pos rfl]
  · rw [pderiv_X_of_ne h, map_zero, mul_zero, if_neg h]

theorem subst_pSeries_subst_curveLog_expLin (lam : Fin S.g → Cp) :
    subst D.pp (subst D.l (S.expLin lam)) = subst D.l (S.expLin (fun i => (p : Cp) * lam i)) := by
  rw [subst_comp_subst_apply (hasSubst_curveLog D) (hasSubst_mulByPrime D), funext (subst_pSeries_curveLog D), subst_smul_expLin]

theorem norm_coeff_pSeries_le_one (i : Fin S.g) (I : Fin S.g →₀ ℕ) : ‖coeff I (D.pp i)‖ ≤ 1 := by
  refine D.cl (Fin S.g) D.pp (constantCoeff_mulByPrime D) (fun a ha => ?_) i I
  rw [← subst_comp_subst_apply (hasSubst_curveLog D) (hasSubst_mulByPrime D), subst_pSeries_subst_curveLog_expLin, ← lin_psmul]
  exact D.int _ (psmul_lat S a 0 ha)

theorem constantCoeff_unitSeries (a : padicRationalSpace p S.h) : constantCoeff (D.ua a) = 1 := by
  rw [FormalLogarithmData.ua, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_curveLog D) (constantCoeff_formalLog₂ D), ← coeff_zero_eq_constantCoeff_apply,
    aedeca_coeff_expLin]
  simp

theorem unitSeries_zero : D.ua 0 = 1 := by
  rw [FormalLogarithmData.ua, aedeca_lin_zero, aedeca_expLin_zero, ← coe_substAlgHom (hasSubst_curveLog D), map_one]

theorem unitSeries_add (a b : padicRationalSpace p S.h) : D.ua (a + b) = D.ua a * D.ua b := by
  rw [FormalLogarithmData.ua, aedeca_lin_add, aedeca_expLin_add, subst_mul (hasSubst_curveLog D)]
  rfl

theorem subst_pSeries_unitSeries (a : padicRationalSpace p S.h) : subst D.pp (D.ua a) = D.ua ((p : ℚ_[p]) • a) := by
  rw [FormalLogarithmData.ua, FormalLogarithmData.ua, subst_pSeries_subst_curveLog_expLin, lin_psmul]

theorem formalLogarithmData_units_property : D.Pua :=
  ⟨norm_coeff_pSeries_le_one D, constantCoeff_mulByPrime D, coeff_single_pSeries D, subst_pSeries_curveLog D, fun a ha => D.int a ha, constantCoeff_unitSeries D, unitSeries_zero D,
    unitSeries_add D, subst_pSeries_unitSeries D⟩

end

end AbsoluteGrothendieck.TiltCurvesLeaf
