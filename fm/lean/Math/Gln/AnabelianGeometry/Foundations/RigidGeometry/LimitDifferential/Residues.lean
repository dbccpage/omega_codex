import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.Linearity
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

theorem laurentResidue_add (x y : K) : C.re (x + y) = C.re x + C.re y := by
  simp [Lr.re, Finset.sum_add_distrib]

theorem norm_residue_mul_le (w t : K) (M : ℝ) (h : ‖t‖ ≤ M) : ‖C.re (w * t)‖ ≤ ‖w‖ * M :=
  (norm_laurent_re_le C _).trans ((norm_mul_le _ _).trans (by gcongr))

theorem residue_mul_limitLogDeriv_eq_gapPart (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) (w : K) :
    C.re (w * LimitLogDeriv C z) = C.re (C.h w * LimitLogDeriv C z) := by
  have := C.um.1
  have hdec : w = C.a w + C.b w + C.h w := ((C.sp w).1).symm
  have hA : C.a w ∈ C.A := ((C.sp (C.a w)).2.2.2.1).mpr ((C.sp w).2.2.2.2.2.1)
  have hbb : C.b (C.b w) = C.b w := by simpa using (C.sp w).2.2.2.2.2.2.2.2 1 (one_mem _)
  have hB : C.b w ∈ C.B := (((C.ft (C.b w)).2.2.1).mp hbb).1
  have h1 : C.re (C.a w * LimitLogDeriv C z) = 0 := by
    refine eq_zero_of_norm_le_mul_inv_prime_pow (l := l) _ ‖C.a w‖ fun n => ?_
    obtain ⟨u, x, y, hd⟩ := exists_levelDatum C hN1 z hz n
    have ha := isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z hz n u x y hd
    obtain ⟨hx, -, -, ux, -, -, -⟩ := hd
    obtain ⟨v, -, hv, hvA, -⟩ := (hN1 K C.toCe).1 x ux
    have h0 : C.re (C.a w * LaurentLogarithmicDerivative C x) = 0 := by
      unfold LaurentLogarithmicDerivative
      rw [ringInverse_eq_of_mul_right_eq_one x v hv, show C.a w * (C.de x * v) = (C.a w * v) * C.de x by ring]
      exact (hL3 r O ℂ_[l] K D C).1 _ (mul_mem hA (hvA hx)) x hx
    have e : C.a w * LimitLogDeriv C z = C.a w * (LimitLogDeriv C z - LaurentLogarithmicDerivative C x) + C.a w * LaurentLogarithmicDerivative C x := by ring
    rw [e, laurentResidue_add, h0, add_zero]
    exact norm_residue_mul_le C _ _ _ (by rw [norm_sub_rev]; exact ha)
  have h2 : C.re (C.b w * LimitLogDeriv C z) = 0 := by
    refine eq_zero_of_norm_le_mul_inv_prime_pow (l := l) _ ‖C.b w‖ fun n => ?_
    obtain ⟨u, x, y, hd⟩ := exists_levelDatum C hN1 z hz n
    have ha := isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z hz n u x y hd
    obtain ⟨-, hy, hu, ux, uy, -, he⟩ := hd
    obtain ⟨v, -, hv, -, hvB⟩ := (hN1 K C.toCe).1 y uy
    have h0 : C.re (C.b w * LaurentLogarithmicDerivative C y) = 0 := by
      unfold LaurentLogarithmicDerivative
      rw [ringInverse_eq_of_mul_right_eq_one y v hv]
      exact re_eq_zero_of_mem_B C _ (mul_mem hB (mul_mem (deriv_mem_B C y hy) (hvB hy)))
    have hxy : ‖LaurentLogarithmicDerivative C x + LaurentLogarithmicDerivative C y‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
      rw [← laurentLogarithmicDerivative_mul C hL1 _ _ (isUnit_of_oneUnit₂ C x ux) (isUnit_of_oneUnit₂ C y uy), ← he,
        laurentLogarithmicDerivative_pow C hL1 u (isUnit_of_oneUnit₂ C u hu)]
      calc _ ≤ ‖((l ^ n : ℕ) : K)‖ * ‖LaurentLogarithmicDerivative C u‖ := norm_mul_le _ _
        _ ≤ ((l : ℝ) ^ n)⁻¹ * 1 := by
            gcongr
            · exact norm_prime_pow_natCast_le C n
            · exact norm_laurentLogarithmicDerivative_le_one C hL1 u hu
        _ = _ := mul_one _
    have hya : ‖LimitLogDeriv C z + LaurentLogarithmicDerivative C y‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
      have e : LimitLogDeriv C z + LaurentLogarithmicDerivative C y = (LaurentLogarithmicDerivative C x + LaurentLogarithmicDerivative C y) + -(LaurentLogarithmicDerivative C x - LimitLogDeriv C z) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxy (by rw [norm_neg]; exact ha))
    have e : C.b w * LimitLogDeriv C z = C.b w * (LimitLogDeriv C z + LaurentLogarithmicDerivative C y) - C.b w * LaurentLogarithmicDerivative C y := by ring
    rw [e, laurent_re_sub, h0, sub_zero]
    exact norm_residue_mul_le C _ _ _ hya
  conv_lhs => rw [hdec]
  rw [add_mul, add_mul, laurentResidue_add, laurentResidue_add, h1, h2, zero_add, zero_add]

end D
end PadicSections.G.LocalCurveModels
