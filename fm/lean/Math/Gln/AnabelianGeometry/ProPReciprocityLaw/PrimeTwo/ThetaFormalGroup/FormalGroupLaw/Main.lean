import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.FormalGroupLaw.IntegralityCriterion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.FormalGroupLaw.TheoremOfTheCube

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
open MvPowerSeries
open ProP.Count (Mat)
open ProP.Comparison (BoundedBy HasCoeffsIn evalAt evalAt_mul evalAt_origin IsTangent ThetaSystem)
open ProP.Comparison.Model (along map_along map_pderiv unitBall hasCoeffsIn_of_mul)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω) {f u : (Fin (g + g) → ℂ) → ℂ}

def additionSeries (f u : (Fin (g + g) → ℂ) → ℂ) : MvPowerSeries (Fin g ⊕ Fin g) ℂ_[2] :=
  pairQuotient M 2 (along 1 1 (frameGerm M.per f) * along 1 (-1) (frameGerm M.per u))

theorem constantCoeff_additionSeries (f u) : constantCoeff (additionSeries M f u) = ι (f 0 * u 0) := by
  simp [additionSeries, pairQuotient, IsTangent.constantCoeff_expandPair, constantCoeff_frameGerm]

theorem additionSeries_form (j j') : letI T := M.isNormalised.isTangent
    additionSeries M (M.form j) (M.form j') = T.expandPair (along 1 1 (M.system.form j * M.system.inv)) *
      T.expandPair (along 1 (-1) (M.system.form j' * M.system.inv)) * M.law.parallelogram := by
  conv_lhs =>
    rw [additionSeries, pairQuotient, map_mul (map _), map_along, map_along, ← system_form, ← system_form,
      ← M.isNormalised.mul_inv_mul (M.system.form j), ← M.isNormalised.mul_inv_mul (M.system.form j')]
  simp only [law, ThetaSystem.IsNormalised.law, ThetaSystem.parallelogram, map_mul]
  ring

theorem parallelogram_eq : M.law.parallelogram = additionSeries M (M.form none) (M.form none) := by
  simp only [additionSeries_form, M.isNormalised.form_mul_inv, map_one, one_mul]

theorem add_mul_parallelogram (a) :
    M.law.add a * M.law.parallelogram = additionSeries M (M.form (some a)) (M.form none) := by
  rw [additionSeries_form, M.isNormalised.form_mul_inv, map_one, map_one, mul_one]
  rfl

theorem sub_mul_parallelogram (a) :
    M.law.sub a * M.law.parallelogram = additionSeries M (M.form none) (M.form (some a)) := by
  rw [additionSeries_form, M.isNormalised.form_mul_inv, map_one, map_one, one_mul]
  rfl

variable {M} (H : HasCoordinates ι Ω) (S : HasSeries M) {x y : Fin (g + g) → ℚ}
include H S

theorem boundedBy_additionSeries_and_evalAt_eq (hf : f ∈ ofDegree Ω 1) (hu : u ∈ ofDegree Ω 1) (bf : SupLE ι 1 f) (bu : SupLE ι 1 u) :
    BoundedBy 1 (additionSeries M f u) ∧ ∀ x y, ReducesToZero ι Ω x → ReducesToZero ι Ω y →
      evalAt (Sum.elim (M.point x) (M.point y)) (additionSeries M f u) =
        ι (f (toComplex (x + y)) * u (toComplex (x - y)) /
          (M.form none (toComplex x) * M.form none (toComplex y)) ^ 2) := by
  simp only [map_add, map_sub]
  refine (isIntegralPair_add_sub hf hu bf bu).series H S ?_
  simpa [sub_eq_add_neg] using (hasPairGerm_along M (hasTaylor_frameMap M hf) 1 1).mul
    (hasPairGerm_along M (hasTaylor_frameMap M hu) 1 (-1))

theorem additionIsOver : AdditionIsOver M.isNormalised (unitBall ℂ_[2]) := by
  have b (j j') := (boundedBy_additionSeries_and_evalAt_eq H S (M.form_mem j) (M.form_mem j') (M.parameters.integral j)
    (M.parameters.integral j')).1
  have unit : BoundedBy 1 M.law.parallelogram := parallelogram_eq M ▸ b none none
  have cancel {F} (hF : BoundedBy 1 (F * M.law.parallelogram)) : HasCoeffsIn (unitBall ℂ_[2]) F :=
    hasCoeffsIn_of_mul hF unit (by simp [parallelogram_eq, constantCoeff_additionSeries, form_origin])
  exact ⟨fun a => cancel (F := M.law.add a) (add_mul_parallelogram M a ▸ b _ _),
    fun a => cancel (F := M.law.sub a) (sub_mul_parallelogram M a ▸ b _ _), unit,
    fun j => cancel (boundedBy_coboundary_mul M j H S)⟩

theorem isOver_law {K : IntermediateField ℚ_[2] ℂ_[2]} (hK : ∀ j d, ι (coeff d (frameGerm M.per (M.form j))) ∈ K) :
    M.law.IsOver (Comparison.integers K) :=
  ((additionIsOver_of_form (R := K.toSubring) _ fun j => by rw [system_form]; exact hK j).inf
    (additionIsOver H S)).isOver fun k k' => by simp [system_form, ← map_pderiv, form, M.frame.hessian]

theorem reducesToZero_add_sub (hx : ReducesToZero ι Ω x) (hy : ReducesToZero ι Ω y) :
    ReducesToZero ι Ω (x + y) ∧ ReducesToZero ι Ω (x - y) := by
  have near {f u} (hf : f ∈ ofDegree Ω 1) (hu : u ∈ ofDegree Ω 1) (bf : SupLE ι 1 f) (bu : SupLE ι 1 u) :
      ‖ι (f (toComplex (x + y)) * u (toComplex (x - y)) /
        (M.form none (toComplex x) * M.form none (toComplex y)) ^ 2) - ι (f 0 * u 0)‖ < 1 := by
    obtain ⟨b, e⟩ := boundedBy_additionSeries_and_evalAt_eq H S hf hu bf bu
    have small := norm_pair_lt S hx hy
    have h := b.norm_evalAt_sub_le (b := 0) small (by simp)
    rw [e x y hx hy, evalAt_origin, constantCoeff_additionSeries, sub_zero, one_mul] at h
    exact h.trans_lt small
  have m := M.form_mem none
  have b : SupLE ι 1 (M.form none) := M.parameters.integral none
  have unit : ‖ι (M.form none (toComplex (x + y)))‖ * ‖ι (M.form none (toComplex (x - y)))‖ = 1 := by
    have h := near m m b b
    rw [form_origin, ite_eq_left rfl, mul_one, map_one, ← norm_one (α := ℂ_[2])] at h
    simpa [(S.norm x hx).2, (S.norm y hy).2] using
      (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)
  have add := (b (x + y)).antisymm (unit.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (b _)))
  rw [add, one_mul] at unit
  constructor <;> intro s bs h0
  · simpa [-map_sub, h0, unit, (S.norm x hx).2, (S.norm y hy).2] using near (thetaForm_mem M.isPeriodMatrix s) m bs b
  · simpa [-map_add, h0, add, (S.norm x hx).2, (S.norm y hy).2] using near m (thetaForm_mem M.isPeriodMatrix s) b bs

theorem hasPoints : HasPoints M where
  zero := ⟨fun s _ h => by simp [h], funext fun a => by simp [point, form_origin]⟩
  periodic x n := by
    obtain ⟨c, hc, e⟩ := exists_unit_of_period ι (1 • Family.riemannForm ℤ g) (x := x) n fun _ => rfl
    have e (s) := e Ω _ (thetaForm_mem M.isPeriodMatrix s)
    have ne : c ≠ 0 := by rintro rfl; simp at hc
    exact ⟨by simp [ReducesToZero, e, hc], funext fun a => by simp only [point, form, e, mul_div_mul_left _ _ ne]⟩
  norm := S.norm
  add x y hx hy := by
    obtain ⟨add, sub⟩ := reducesToZero_add_sub H S hx hy
    have value (j) := (boundedBy_additionSeries_and_evalAt_eq H S (M.form_mem j) (M.form_mem none) (M.parameters.integral j)
      (M.parameters.integral none)).2 x y hx hy
    have ne {x} (hx : ReducesToZero ι Ω x) := norm_ne_zero_iff.1 ((S.norm x hx).2.trans_ne one_ne_zero)
    simp only [map_div₀, map_mul, map_pow] at value
    refine ⟨add, sub, fun a => ?_, ?_⟩
    · have A := additionIsOver H S
      have e := evalAt_mul (f := M.law.add a) (h := M.law.parallelogram) (BoundedBy.isConvergent (A.add a))
        (BoundedBy.isConvergent A.parallelogram) (norm_pair_lt S hx hy)
      rw [add_mul_parallelogram, parallelogram_eq, value, value, ← mul_div_assoc, ← mul_assoc,
        div_left_inj' (pow_ne_zero 2 (mul_ne_zero (ne hx) (ne hy))), mul_left_inj' (ne sub)] at e
      rwa [point, map_div₀, div_eq_iff (ne add)]
    · rw [parallelogram_eq, value, ← mul_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero (ne hx) (ne hy)))]

omit H S

theorem lawIsIntegral (H : CoordinatesExist ι) (S : ModelsHaveSeries ι) (J : JetsAreRational ι) : LawIsIntegral ι :=
  fun g Ω M K hK => isOver_law (H g Ω M.isPeriodMatrix M.good) (S g Ω M) fun j => J g Ω M K hK _ (hK.2 j)

theorem modelsHavePoints (H : CoordinatesExist ι) (S : ModelsHaveSeries ι) : ModelsHavePoints ι :=
  fun g Ω M => hasPoints (H g Ω M.isPeriodMatrix M.good) (S g Ω M)

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Law
