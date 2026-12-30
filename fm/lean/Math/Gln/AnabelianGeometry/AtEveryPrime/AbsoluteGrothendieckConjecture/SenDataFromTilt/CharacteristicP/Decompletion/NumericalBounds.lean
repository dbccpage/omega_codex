import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.NumericalBounds

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem decompletion_numerical_bounds_atEveryPrime (hp3 : 2 ≤ p) (m : ℕ) (hm : 3 ≤ m) (ep : ℝ) (hep0 : 0 ≤ ep)
    (hep : ep < 1 / 8) :
    tateSenConstTwo p m ^ 2 * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
        ((p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ))) < 1 ∧
    tateSenConstTwo p m * ((p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ))) ≤ (p : ℝ)⁻¹ ∧
    tateSenConstTwo p m * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
        ((p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ))) < 1 ∧
    0 ≤ (p : ℝ) ^ ep * (p : ℝ) ^ (-(3 : ℤ)) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set c : ℝ := (p : ℝ) ^ (1 - (m : ℝ)) / ((p : ℝ) - 1) with hc
  have hpm : (p : ℝ) ^ (1 - (m : ℝ)) ≤ 1 / 4 := by
    calc (p : ℝ) ^ (1 - (m : ℝ)) ≤ (p : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
      _ = 1 / p ^ 2 := by rw [Real.rpow_neg hp0.le, Real.rpow_two, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hc0 : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hc6 : c ≤ 1 / 4 := by
    rw [hc, div_le_iff₀ (by linarith)]
    nlinarith
  have hq : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hC : tateSenConstTwo p m = (p : ℝ) ^ c := rfl
  have hz : (p : ℝ) ^ (-(3 : ℤ)) = (p : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_intCast]; norm_num
  have e1 : ∀ x : ℝ, ((p : ℝ) ^ x) ^ 2 = (p : ℝ) ^ (2 * x) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; ring_nf
  have hpos : ∀ x : ℝ, 0 < (p : ℝ) ^ x := fun x => Real.rpow_pos_of_pos hp0 x
  rw [hC, hz, e1]
  refine ⟨?_, ?_, ?_, by positivity⟩
  · rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  · rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  · rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
