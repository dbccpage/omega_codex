import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg Filter Topology Set
open scoped Classical NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanValueFourth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.PrimePowerMeans

lemma key (x : ℝ) (hx : 2 ≤ x) (i : ℕ) :
    Real.log x / x ^ (i + 2) ≤ 8 * x ^ (-(3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (i + 2) := by
  have h0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div h0.le (ε := 1 / 2) (by norm_num)
    calc _ ≤ _ := this
      _ = _ := by ring
  have h2 : x ^ (-(3 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) / x ^ 2 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_sub h0]; norm_num
  have h3 : (1 / x) ^ i ≤ (1 / 2 : ℝ) ^ i :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos hx) i
  calc Real.log x / x ^ (i + 2) ≤ 2 * x ^ (1 / 2 : ℝ) / x ^ (i + 2) := by gcongr
    _ = 2 * (x ^ (1 / 2 : ℝ) / x ^ 2) * (1 / x) ^ i := by rw [one_div_pow, pow_add]; field_simp
    _ ≤ 2 * (x ^ (1 / 2 : ℝ) / x ^ 2) * (1 / 2 : ℝ) ^ i := by gcongr
    _ = _ := by rw [h2]; ring

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → PrimePowerMeanOfSummable → HigherPrimePowersMeanZero := by
  intro hq1 hq2 hd F _ _ S g A hA h1
  apply hd
  have hq : ∀ v : Pl F, 2 ≤ q v := (hq1 F).1
  have hs : Summable fun p : PlaceExponentPair F => (|A| * 8 * q p.1 ^ (-(3 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (p.2 : ℕ) := by
    refine Summable.mul_of_nonneg (f := fun v : Pl F => |A| * 8 * q v ^ (-(3 / 2 : ℝ)))
      (g := fun j : ℕ+ => (1 / 2 : ℝ) ^ (j : ℕ)) ((hq2 F (3 / 2) (by norm_num)).mul_left _)
      (summable_geometric_two.comp_injective PNat.coe_injective) ?_ ?_
    · intro v
      have : 0 < q v := by linarith [hq v]
      show 0 ≤ |A| * 8 * q v ^ (-(3 / 2 : ℝ))
      positivity
    · intro j
      show 0 ≤ (1 / 2 : ℝ) ^ (j : ℕ)
      positivity
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · rintro ⟨v, j⟩
    have h0 : 0 < q v := by linarith [hq v]
    have hl : 0 ≤ Real.log (q v) := Real.log_nonneg (by linarith [hq v])
    have : 0 < Qp (v, j) := by unfold Qp; positivity
    dsimp only
    split_ifs
    · exact le_rfl
    · positivity
  · rintro ⟨v, j⟩
    have h0 : 0 < q v := by linarith [hq v]
    have hl : 0 ≤ Real.log (q v) := Real.log_nonneg (by linarith [hq v])
    dsimp only
    split_ifs with hv
    · positivity
    · rcases Nat.lt_or_ge (j : ℕ) 2 with hj | hj
      · have : j = 1 := PNat.eq (by have := j.pos; rw [PNat.one_coe]; omega)
        subst this
        rw [h1 v hv]
        simp only [NNReal.coe_zero, zero_mul, zero_div]
        positivity
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj
        have hk := key (q v) (hq v) i
        have hg : (g (v, j) : ℝ) ≤ |A| := (hA (v, j) hv).trans (le_abs_self A)
        have hQ : Qp (v, j) = q v ^ (i + 2) := by unfold Qp; simp only; rw [hi, add_comm]
        rw [hQ, hi, add_comm 2 i, mul_div_assoc]
        calc (g (v, j) : ℝ) * (Real.log (q v) / q v ^ (i + 2))
            ≤ |A| * (8 * q v ^ (-(3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (i + 2)) := by
              apply mul_le_mul hg hk (by positivity) (abs_nonneg A)
          _ = _ := by ring

end GeneralLinearForms.Proofs₂.PrimePowerMeanValueFourth
