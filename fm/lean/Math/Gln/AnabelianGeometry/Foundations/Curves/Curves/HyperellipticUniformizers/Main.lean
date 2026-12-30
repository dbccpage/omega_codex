import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.ChartAtInfinity

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem curvePointPlaceUnique_holds : CurvePointPlaceUnique.{u} := by
  intro K F _ _ _ _ f g C hs V V'
  obtain ⟨-, h2, hsq, hdeg⟩ := hs
  have hf0 : f ≠ 0 := hsq.ne_zero
  have hd : f.natDegree ≤ 2 * g + 2 := by omega
  refine ⟨fun a b hV hV' => (isUnif_coordinates_at_point C.eq C.gen h2 (curve_y_ne_zero₂ C hf0) a (curve_x_sub_const_ne_zero C a)
      (exists_X_sub_C_mul_of_squarefree hsq)).1 V V' b hV hV', fun w hV hV' => ?_⟩
  exact (isUnif_coordinates_at_point (curve_equation_at_infinity C g hd) (adjoin_chart_at_infinity_eq_top C g) h2
    (div_ne_zero (curve_y_ne_zero₂ C hf0) (pow_ne_zero _ (curve_x_ne_zero₃ C))) 0 (curve_x_inv_sub_const_ne_zero C 0)
    (reflect_simple_root_at_zero g hf0 hdeg)).1 V V' w hV hV'

theorem hyperellipticUniformizers_holds : HyperellipticUniformizers.{u} := by
  intro K F _ _ _ _ f g C hs V
  obtain ⟨-, h2, hsq, hdeg⟩ := hs
  have hf0 : f ≠ 0 := hsq.ne_zero
  have hd : f.natDegree ≤ 2 * g + 2 := by omega
  have G2 := isUnif_coordinates_at_point (curve_equation_at_infinity C g hd) (adjoin_chart_at_infinity_eq_top C g) h2
    (div_ne_zero (curve_y_ne_zero₂ C hf0) (pow_ne_zero _ (curve_x_ne_zero₃ C))) 0 (curve_x_inv_sub_const_ne_zero C 0)
    (reflect_simple_root_at_zero g hf0 hdeg)
  refine ⟨fun a b hV hb => (isUnif_coordinates_at_point C.eq C.gen h2 (curve_y_ne_zero₂ C hf0) a (curve_x_sub_const_ne_zero C a)
      (exists_X_sub_C_mul_of_squarefree hsq)).2.1 V b hV hb,
    fun a hV => (isUnif_coordinates_at_point C.eq C.gen h2 (curve_y_ne_zero₂ C hf0) a (curve_x_sub_const_ne_zero C a)
      (exists_X_sub_C_mul_of_squarefree hsq)).2.2 V hV,
    fun w hV hw => ?_, fun hV => G2.2.2 V hV⟩
  have := G2.2.1 V w hV hw
  rwa [map_zero, sub_zero] at this
