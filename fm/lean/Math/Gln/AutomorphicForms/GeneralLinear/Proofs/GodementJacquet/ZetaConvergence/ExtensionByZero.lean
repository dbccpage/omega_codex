import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open Matrix MeasureTheory

namespace GeneralLinearForms.GodementJacquet.ZetaIntegrability

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem cont_of : Continuous (fun x : Mx n K => of x) := continuous_id

theorem cont_det : Continuous (fun x : Mx n K => (of x).det) := cont_of.matrix_det

theorem cont_unit : Continuous (fun y : {x : Mx n K | IsUnit (of x)} => (y.2 : IsUnit (of y.1)).unit) := by
  rw [Units.continuous_iff]
  constructor
  · have : (Units.val ∘ fun y : {x : Mx n K | IsUnit (of x)} => (y.2 : IsUnit (of y.1)).unit) =
        fun y => of y.1 := by
      funext y; exact IsUnit.unit_spec _
    rw [this]; exact cont_of.comp continuous_subtype_val
  · have : (fun y : {x : Mx n K | IsUnit (of x)} => (((y.2 : IsUnit (of y.1)).unit⁻¹ : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) = fun y => (of y.1)⁻¹ := by
      funext y; rw [coe_units_inv, IsUnit.unit_spec]
    rw [this]
    apply continuous_iff_continuousAt.mpr
    intro y
    apply ContinuousAt.comp (g := Inv.inv) ?_ (cont_of.comp continuous_subtype_val).continuousAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp y.2).ne_zero

theorem cont_sz (r : ℕ) : Continuous (fun y : GL (Fin n) K => ((sz y : ℝ) : ℂ) ^ r) := by
  have hv : Continuous fun y : GL (Fin n) K => y.val := Units.continuous_val
  have hi : Continuous fun y : GL (Fin n) K => y.inv := Units.continuous_coe_inv
  have : Continuous fun y : GL (Fin n) K => sz y := by
    unfold sz
    exact continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hv.matrix_elem a b).norm).add ((hi.matrix_elem a b).norm))
  exact (Complex.continuous_ofReal.comp this).pow r

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem measurable_ex0 (f : GL (Fin n) K → ℂ) (hf : Continuous f) : Measurable (ex0 f) := by
  set U : Set (Mx n K) := {x | IsUnit (of x)} with hUdef
  have hU : IsOpen U := by
    have : U = (fun x : Mx n K => (of x).det) ⁻¹' {0}ᶜ := by
      ext x; simp [U, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage cont_det
  apply measurable_of_restrict_of_restrict_compl hU.measurableSet
  · have : U.domRestrict (ex0 f) = f ∘ (fun y : U => (y.2 : IsUnit (of y.1)).unit) := by
      funext y
      show ex0 f y.1 = f _
      unfold ex0
      rw [dif_pos (show IsUnit (of y.1) from y.2)]
    rw [this]; exact (hf.comp cont_unit).measurable
  · have : Uᶜ.domRestrict (ex0 f) = fun _ => 0 := by
      funext y
      show ex0 f y.1 = 0
      unfold ex0
      rw [dif_neg (show ¬ IsUnit (of y.1) from y.2)]
    rw [this]; exact measurable_const

end

end GeneralLinearForms.GodementJacquet.ZetaIntegrability
