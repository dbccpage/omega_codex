import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Fractions
import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module FractionHeight Real DigitHeight WittVanishing Finset Matrix Subring

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {T : ℝ} {Λ : Subring (𝓞 F)}

variable (Λ n T) in
def SmallInterpolantsAbove : Prop := ∀ S : HeightScales F n,
  S.L ^ 8 * logRootDiscr F ≤ S.W * S.J → 128 * n ^ 2 * T ≤ S.J → Nonempty (S.SmallInterpolants Λ)

theorem smallInterpolantsAbove_of_isCriticalValue {m : 𝓞 F} (m_ne : m ≠ 0)
    (m_le : logHouse m ≤ 16 * n ^ 2 * T)
    (flat : ∀ x ∈ Λ, IsCriticalValue n (m * x)) : SmallInterpolantsAbove n T Λ := by
  intro S discr_le small
  have J_pos := S.J_pos
  let r := 2 * S.L + 1
  have le_pow : 2 * finrank ℚ F ≤ 2 ^ r := by
    rify
    grw [le_exp_of_log_le S.log_finrank_le, ← exp_one_pow, exp_one_lt_three, pow_succ', pow_mul]
    gcongr
    norm_num
  let y := 3 * (S.W * S.J / S.L ^ 8)
  have field : BoundsDegreeDiscr F (exp y) := by
    refine ⟨exp_le_exp.2 ?_⟩
    grw [logDegreeRootDiscr, S.log_finrank_le, (le_div_iff₀' S.scales.pos_of_isMonomial).2 discr_le]
    exact S.scales.le_monomial
  obtain ⟨s, card_le, hs, presents⟩ :=
    field.exists_small_interpolant_of_isCriticalValue S.depth_pos le_pow (by grind [S.le_L])
  have r_bounded := S.scales.boundedBy_of_nonneg_of_le (y := r) (x := 2 * S.L + 1) (by simp [r])
  replace card_le : (#s : ℝ) ≤ S.L ^ 4 := by
    grw [card_le, Nat.cast_pow]
    exact S.scales.le_monomial
  have degree_le : (r : ℝ) ^ 4 ≤ S.W ^ 3 := S.scales.le_monomial
  have size_le (x) (hx : x ∈ s) : logHouse x ≤ S.W * S.J :=
    calc _ ≤ r ^ 5 * y := logHouse_le_of_house_le (by positivity)
            (by simpa [← exp_nat_mul] using hs.house_le x hx)
      _ ≤ _ := S.scales.le_monomial
  let g : Fin #s ↪ 𝓞 F := s.equivFin.symm.toEmbedding.trans (.subtype _)
  have numbered : ↑s ⊆ Set.range g := fun y hy => ⟨s.equivFin ⟨y, hy⟩, by simp [g]⟩
  refine ⟨_, g, m, card_le, fun i => size_le _ (s.equivFin.symm i).2, m_ne, fun z hz x hx => ?_⟩
  obtain ⟨P, hP, vanishes, norm_le⟩ := presents _ (flat x hx.1)
  obtain ⟨c, jets_eq, c_le⟩ :=
    IntegerVarPolynomial.exists_taylorMatrix_mulVec_eq numbered
      (IntegerVarPolynomial.ofDegreeLE_mono (k' := S.W ^ 3) (mod_cast degree_le) subset_rfl hP)
      vanishes
  refine ⟨c, jets_eq, fun e => (c_le e).trans ?_⟩
  have factor_le : r ^ 3 * 2 + 1 ≤ S.J / 8 := S.scales.le_monomial
  have term_le : 2 * r ^ 9 * y + 1 ≤ S.W ^ 2 * S.J := S.scales.le_monomial
  calc IntegerVarPolynomial.houseNorm P
      ≤ exp 2 ^ r ^ 3 * exp (logHouse m + z) + exp y ^ (2 * r ^ 9) := by
        grw [norm_le, house_le_exp_logHouse, logHouse_mul_le, hx.2, ← add_one_le_exp 2,
          two_add_one_eq_three]
    _ = exp (r ^ 3 * 2 + (logHouse m + z)) + exp (2 * r ^ 9 * y) := by
        simp [← exp_nat_mul, ← exp_add]
    _ ≤ exp (z + S.J - 1) + exp (z + S.J - 1) := by
        gcongr exp ?_ + exp ?_
        · linarith only [factor_le, m_le, small, J_pos]
        · linarith only [term_le, J_pos, hz]
    _ ≤ exp (z + S.J) := by grw [← mul_two, exp_one_gt_two, ← exp_add, sub_add_cancel]

theorem smallInterpolantsAbove_rat : SmallInterpolantsAbove n T (⊤ : Subring (𝓞 ℚ)) := by
  refine fun S _ _ => ⟨0, 0, 1, by simp, nofun, one_ne_zero, fun z _ x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  refine ⟨fun _ => c,
    by simp [Interpolates, mulVec, dotProduct, taylorMatrix, funext_iff], fun _ => ?_⟩
  grw [← S.J_pos, add_zero, ← hx.2, ← house_le_exp_logHouse]
  simp

end WittVanishing
