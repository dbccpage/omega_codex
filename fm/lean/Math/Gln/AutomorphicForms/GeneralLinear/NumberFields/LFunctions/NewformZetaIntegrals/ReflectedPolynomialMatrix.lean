import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open RamanujanSelberg Matrix
open scoped Classical Polynomial ComplexConjugate

namespace GeneralLinearForms.Newforms

theorem s_det : St_det := by
  intro Q N j M B hQ h0 h
  have ev : ∀ X : ℂ, (M.map (·.eval X)).det = M.det.eval X := fun X => ((Polynomial.evalRingHom X).map_det M).symm
  have h1 : ∀ X ≠ (0 : ℂ), (X ^ j) ^ (N + 1) * star (M.det.eval (refl Q X)) = M.det.eval X * B.det := fun X hX => by
    simpa only [det_smul, det_mul, det_conjTranspose, ev, Fintype.card_fin] using congrArg det (h X hX)
  have h2 : ∀ X : ℂ, M.det.eval X ≠ 0 := fun X hX => by
    have hl : 1 < Q * ‖X‖ ^ 2 := not_le.1 fun hl => h0 X hl hX
    have hX0 : X ≠ 0 := by rintro rfl; norm_num at hl
    have hn := norm_pos_iff.2 hX0
    have := h1 X hX0
    rw [hX, zero_mul, mul_eq_zero, star_eq_zero] at this
    refine this.elim (pow_ne_zero _ (pow_ne_zero _ hX0)) (h0 _ ?_)
    have e : Q * ‖refl Q X‖ ^ 2 = 1 / (Q * ‖X‖ ^ 2) := by
      rw [refl, Complex.norm_conj, norm_div, norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg hQ.le]
      field_simp
    rw [e, div_le_one (by positivity)]
    exact hl.le
  have h3 := Polynomial.eq_C_of_degree_le_zero (not_lt.1 fun hd => (Complex.exists_root hd).elim h2)
  have h4 := h2 0
  have h5 := h1 1 one_ne_zero
  have h6 := h1 2 two_ne_zero
  rw [h3] at h4 h5 h6
  simp only [Polynomial.eval_C, one_pow] at h4 h5 h6
  have h7 := mul_right_cancel₀ (star_ne_zero.2 h4) (h6.trans h5.symm)
  have h8 : (2 ^ j) ^ (N + 1) = 1 := by exact_mod_cast h7
  simpa using h8

end GeneralLinearForms.Newforms
