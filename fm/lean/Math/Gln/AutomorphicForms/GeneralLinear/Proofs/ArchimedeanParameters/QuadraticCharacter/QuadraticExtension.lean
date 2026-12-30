import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.CharacterQuadraticExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanParameters

theorem q2 {k : Type} [Field k] [NumberField k] (v : Pl k) : 2 ≤ q v := by
  unfold q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  exact_mod_cast this

theorem main : NumberFieldPlaces.St_q2 → DegreeOneEulerProductNonzero := by
  intro hq2 k _ _ T e H he hE
  refine ⟨3, ?_⟩
  have hp := hE 3 (by norm_num)
  have nq : ∀ v : Pl k, ‖qs v 3‖ = q v ^ (-3 : ℝ) := by
    intro v
    unfold qs
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [q2 v])]
    norm_num
  have bd : ∀ v : Pl k, ‖e v * qs v 3‖ ≤ q v ^ (-3 : ℝ) := by
    intro v
    rw [norm_mul, nq]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [q2 v]) _) (he v)
  have lt1 : ∀ v : Pl k, q v ^ (-3 : ℝ) < 1 := fun v => Real.rpow_lt_one_of_one_lt_of_neg (by linarith [q2 v]) (by norm_num)
  have hs : Summable fun v : {v // v ∉ T} => ‖-(e v * qs v.1 3)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) ((hq2 k 3 (by norm_num)).subtype _)
    rw [norm_neg]; exact bd v.1
  obtain ⟨P, hP⟩ := multipliable_one_add_of_summable hs
  have hm := hp.mul hP
  have e1 : (fun v : {v // v ∉ T} => (eulerFactorPolynomial {e v} (qs v.1 3))⁻¹ * (1 + -(e v * qs v.1 3))) = fun _ => 1 := by
    funext v
    have : eulerFactorPolynomial {e v} (qs v.1 3) = 1 + -(e v * qs v.1 3) := by simp [eulerFactorPolynomial, sub_eq_add_neg]
    rw [this]
    refine inv_mul_cancel₀ fun h0 => ?_
    have : e v * qs v.1 3 = 1 := by linear_combination -h0
    have h1 := bd v.1
    rw [this, norm_one] at h1
    linarith [lt1 v.1]
  rw [e1] at hm
  have := hm.unique hasProd_one
  intro h0
  rw [h0, zero_mul] at this
  exact zero_ne_one this

end GeneralLinearForms.Proofs₂.CharacterQuadraticExtension
