import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion.ExpansionAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion.CoefficientBound

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem expansion_at_place : FirstAuxiliaryStatement k F := expansion_at_place_holds

open Polynomial in
theorem expansion_algebraic (V : Place k F) {t : F} (ht : IsUnif V t) (j : V.1 →+* PowerSeries k) (hj : IsExp V t j) (z : V.1) :
    ∃ P : k[X][X], P ≠ 0 ∧ evalAtPowerSeries (j z) P = 0 := by
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).mp ht.2.1.le
  have htr : Transcendental k t := fun ha => not_valuation_lt_one_of_isAlgebraic V ht.1 ha ht.2.1
  have := (poleDivisorDegree_holds₂ t htr).1
  have h1 : IsAlgebraic k⟮t⟯ (z : F) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨P0, hP0, hP1⟩ := (IntermediateField.isAlgebraic_adjoin_iff).mp h1
  let e := Polynomial.algEquivOfTranscendental k t htr
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (e : k[X] →+* Algebra.adjoin k {t}) e.surjective P0
  refine ⟨P, fun h => hP0 (by rw [h, Polynomial.map_zero]), ?_⟩
  let c : k →+* V.1 := (algebraMap k F).codRestrict V.1 V.2.1
  let g : k[X] →+* V.1 := eval₂RingHom c ⟨t, htV⟩
  have h2 : eval₂ g z P = 0 := by
    apply Subtype.ext
    have h3 := hom_eval₂ P g V.1.subtype z
    have h4 : V.1.subtype.comp g = (algebraMap (Algebra.adjoin k {t}) F).comp (e : k[X] →+* Algebra.adjoin k {t}) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [g, e]
        rfl
      · simp [g, e]
    rw [aeval_def, eval₂_map, ← h4] at hP1
    exact h3.trans hP1
  have h5 : j.comp g = coeToPowerSeries.ringHom := RingHom.ext fun q => ringHom_eval_parameter_eq_coe_polynomial c _ j hj.1 (hj.2.1 htV) q
  rw [coe_eval₂RingHom, ← h5, ← hom_eval₂, h2, map_zero]

theorem f5 (p : ℕ) [Fact p.Prime] : PadicExpansionConverges p := by
  intro F _ _ _ _ _ V t j ht hj z
  obtain ⟨P, h0, h1⟩ := exists_annihilating_polynomial_derivative_ne_zero _ (expansion_algebraic V ht j hj z)
  obtain ⟨A, m, χ, R, h2, h3⟩ := exists_algebraic_powerSeries_fixedPoint_equation _ P h0 h1
  obtain ⟨Z, r, hr, h⟩ := algebraic_powerSeries_coeff_mem_and_norm_le_pow _ A m χ R h2 h3
  have hr0 : 0 < r := by linarith
  refine ⟨IntermediateField.adjoin ℚ_[p] (Z : Set (PadicAlgCl p)), r⁻¹, r,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, inv_pos.mpr hr0, fun n => ?_⟩
  obtain ⟨h4, h5⟩ := h (IntermediateField.adjoin ℚ_[p] (Z : Set (PadicAlgCl p))).toSubfield
    (fun z hz => IntermediateField.subset_adjoin _ _ hz) n
  refine ⟨h4, ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos hr0 n), ← pow_succ']
  exact h5

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
