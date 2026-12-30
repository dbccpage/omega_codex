import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric

noncomputable section
namespace GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem q_pos (h1 : NumberFieldPlaces.St_q1) (v : Pl k) : 0 < q v := lt_of_lt_of_le two_pos ((h1 k).1 v)
theorem one_lt_q (h1 : NumberFieldPlaces.St_q1) (v : Pl k) : 1 < q v := lt_of_lt_of_le one_lt_two ((h1 k).1 v)
theorem log_q_pos (h1 : NumberFieldPlaces.St_q1) (v : Pl k) : 0 < Real.log (q v) := Real.log_pos (one_lt_q h1 v)
theorem residueCardPow_pos (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) : 0 < Qp p := pow_pos (q_pos h1 _) _
theorem one_lt_primePowerNorm (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) : 1 < Qp p := one_lt_pow₀ (one_lt_q h1 _) p.2.ne_zero
theorem residueCardPow_rpow (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) (x : ℝ) : Qp p ^ x = (q p.1 ^ x) ^ (p.2 : ℕ) := by
  unfold Qp
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos h1 _).le, ← Real.rpow_mul (q_pos h1 _).le, mul_comm]
theorem log_primePowerNorm (p : PlaceExponentPair k) : Real.log (Qp p) = (p.2 : ℕ) * Real.log (q p.1) := by
  unfold Qp; rw [Real.log_pow]
theorem residueCardPow_cpow_neg_ofReal (h1 : NumberFieldPlaces.St_q1) (p : PlaceExponentPair k) (x : ℝ) : (Qp p : ℂ) ^ (-(x : ℂ)) = ((Qp p ^ (-x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (residueCardPow_pos h1 p).le]; simp

end GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas
