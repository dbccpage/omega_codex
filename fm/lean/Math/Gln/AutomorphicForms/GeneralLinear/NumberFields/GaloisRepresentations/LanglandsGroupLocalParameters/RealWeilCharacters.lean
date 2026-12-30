import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps

open Complex
open scoped ComplexConjugate

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.Twisted

theorem s_signs : St_signs := fun χ μ h w o => by
  have o' : QuaternionForms.WeilReal.phase w = 0 := o
  induction h with
  | one β =>
    rw [Multiset.map_singleton, Multiset.sum_singleton, ← exp_conj]
    congr 1
    simp
    ring
  | sign β =>
    beta_reduce
    rw [Multiset.map_singleton, Multiset.sum_singleton, ite_eq_left o', map_mul, ← exp_conj, map_neg, map_one, ← exp_pi_mul_I, ← exp_add]
    congr 1
    simp
    ring
  | @induced β n hn =>
    have e : ((Real.pi * ((n : ℂ) / 2 + 1 - β * I).re + QuaternionForms.WeilReal.pos w * ((n : ℂ) / 2 + 1 - β * I).im : ℝ) : ℂ) * I =
        ((Real.pi * ((n : ℂ) / 2 - β * I).re + QuaternionForms.WeilReal.pos w * ((n : ℂ) / 2 - β * I).im : ℝ) : ℂ) * I + Real.pi * I := by
      simp
      ring
    beta_reduce
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, e, exp_add, exp_pi_mul_I, o', zero_pow hn.ne']
    simp
  | zero => simp
  | add _ _ a b => rw [Pi.add_apply, map_add, a, b, Multiset.map_add, Multiset.sum_add]

end GeneralLinearForms.Langlands
