import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.FunctionalEquation

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem map_ratCast_artinHasseLog {K : Type} [NontriviallyNormedField K] [CharZero K] :
    map (Rat.castHom K) (lg p fun _ : ℕ => (1 : ℚ)) = lg p fun _ : ℕ => (1 : K) := by
  ext m
  rw [coeff_map, lg, lg, coeff_mk, coeff_mk]
  split_ifs <;> simp

theorem map_ratCast_artinHasseExp {K : Type} [NontriviallyNormedField K] [CharZero K] :
    map (Rat.castHom K) (ex1 (lg p fun _ : ℕ => (1 : ℚ))) = ex1 (lg p fun _ : ℕ => (1 : K)) := by
  rw [ex1, ex1]
  have h := map_subst (h := Rat.castHom K)
    (HasSubst.of_constantCoeff_zero' (constantCoeff_pTypicalLog (p := p) (fun _ : ℕ => (1 : ℚ)))) (exp ℚ)
  refine h.trans ?_
  have e2 : MvPowerSeries.map (Rat.castHom K) (lg p fun _ : ℕ => (1 : ℚ)) =
      lg p fun _ : ℕ => (1 : K) := map_ratCast_artinHasseLog
  rw [map_exp, e2]

theorem coeff_artinHasseExp_eq_ratCast {K : Type} [NontriviallyNormedField K] [CharZero K] (m : ℕ) :
    coeff m (ex1 (lg p fun _ : ℕ => (1 : K))) =
      ((coeff m (ex1 (lg p fun _ : ℕ => (1 : ℚ))) : ℚ) : K) := by
  rw [← map_ratCast_artinHasseExp, coeff_map]
  rfl

theorem norm_coeff_artinHasse_padic_le_one (m : ℕ) : ‖coeff m (ex1 (lg p fun _ : ℕ => (1 : ℚ_[p])))‖ ≤ 1 :=
  dwork_criterion_padic _ _ (ex1_const (constantCoeff_pTypicalLog _)) (exp_p Padic.norm_p) artinHasse_pow_eq_subst_mul_exp m

variable (p) in
theorem artinHasseIntegrality_holds : ArtinHasseIntegrality p := by
  intro K _ _ _ hp m
  rw [coeff_artinHasseExp_eq_ratCast, norm_rat_le_one_iff hp, ← norm_rat_le_one_iff (K := ℚ_[p]) Padic.norm_p,
    ← coeff_artinHasseExp_eq_ratCast]
  exact norm_coeff_artinHasse_padic_le_one m

end

end AbsoluteGrothendieck.TiltCurvesLeaf
