import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
noncomputable section

theorem norm_charpoly_coeff_shift_sub_le {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] (m : ℕ)
    (A : Matrix (Fin m) (Fin m) K) (τK : K →+* K) (c t la' sla' v : K) (ε0 e : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hc : ‖c‖ = 1) (hcv : c * sla' = v * la') (hv : ‖v - 1‖ ≤ e)
    (ht : ‖t‖ ≤ 1) (hsl : ‖sla'‖ = ‖la'‖) (hla0 : 0 < ‖la'‖) (hε0 : 0 ≤ ε0) (hεe : ε0 ≤ e)
    (hχ : ∀ k, ‖(Matrix.charpoly (c⁻¹ • A.map τK + t • (1 : Matrix (Fin m) (Fin m) K))).coeff k -
      A.charpoly.coeff k‖ ≤ ε0) (k : ℕ) (hkm : k ≤ m) :
    ‖sla' ^ k * τK (A.charpoly.coeff (m - k)) -
      ∑ j ∈ Finset.range (k + 1), (((m - j).choose (k - j) : ℕ) : K) * (la' * t) ^ (k - j) *
        (la' ^ j * A.charpoly.coeff (m - j))‖ ≤ e * ‖la'‖ ^ k := by
  set χ := A.charpoly with hχdef
  set χ' := (c⁻¹ • A.map τK + t • (1 : Matrix (Fin m) (Fin m) K)).charpoly with hχ'def
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  set T := (taylor t χ').coeff (m - k) with hTdef
  have hτχ : τK (χ.coeff (m - k)) = c ^ k * T := by
    have hcomp := charpoly_smul_add_scalar_comp (A.map τK) c⁻¹ t
    rw [← hχ'def] at hcomp
    have hmap : (A.map τK).charpoly = χ.map τK := Matrix.charpoly_map A τK
    rw [hmap] at hcomp
    have h1 : (χ'.comp (C c⁻¹ * X + C t)).coeff (m - k) =
        (C (c⁻¹ ^ m) * χ.map τK).coeff (m - k) := by rw [hcomp]
    rw [show C c⁻¹ * X + C t = (X + C t).comp (C c⁻¹ * X) by simp [add_comp], ← comp_assoc,
      ← taylor_apply, coeff_comp_C_mul_X₂, coeff_C_mul, coeff_map, ← hTdef] at h1
    have h2 : c ^ m * (c⁻¹ ^ (m - k) * T) = c ^ m * (c⁻¹ ^ m * τK (χ.coeff (m - k))) := by
      rw [h1]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_mul] at h2
    have hck : c ^ m * c⁻¹ ^ (m - k) = c ^ k := by
      rw [inv_pow, pow_sub₀ c hc0 hkm]
      field_simp
    rw [← h2, hck]
  have hdeg : (hasseDeriv (m - k) χ').natDegree < k + 1 := by
    have h1 := natDegree_hasseDeriv_le χ' (m - k)
    have h2 : χ'.natDegree = m := by rw [hχ'def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  have hT : la' ^ k * T = ∑ j ∈ Finset.range (k + 1), (((m - j).choose (k - j) : ℕ) : K) *
      (la' * t) ^ (k - j) * (la' ^ j * χ'.coeff (m - j)) := by
    rw [hTdef, taylor_coeff, eval_eq_sum_range' hdeg, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hasseDeriv_coeff]
    have e1 : k + 1 - 1 - j + (m - k) = m - j := by omega
    have e2 : (m - j).choose (m - k) = (m - j).choose (k - j) := by
      have : m - k = (m - j) - (k - j) := by omega
      rw [this, Nat.choose_symm (by omega)]
    have e3 : k + 1 - 1 - j = k - j := by omega
    rw [e1, e2, e3]
    have e4 : la' ^ k = la' ^ (k - j) * la' ^ j := by rw [← pow_add]; congr 1; omega
    rw [e4, mul_pow]
    ring
  have hv1 : ‖v‖ = 1 := by
    have h := congrArg norm hcv
    rw [norm_mul, norm_mul, hc, one_mul, hsl] at h
    have : ‖v‖ * ‖la'‖ = 1 * ‖la'‖ := by rw [← h, one_mul]
    exact mul_right_cancel₀ (ne_of_gt hla0) this
  have hvk : ‖v ^ k - 1‖ ≤ e := by
    rw [← geom_sum_mul, norm_mul]
    have hs : ‖∑ i ∈ Finset.range k, v ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_pow, hv1, one_pow]
    calc ‖∑ i ∈ Finset.range k, v ^ i‖ * ‖v - 1‖ ≤ 1 * e :=
          mul_le_mul hs hv (norm_nonneg _) zero_le_one
      _ = e := one_mul e
  have hχint := norm_charpoly_coeff_le_one A hA
  have hterm : ∀ j ∈ Finset.range (k + 1), ∀ x : K,
      ‖(((m - j).choose (k - j) : ℕ) : K) * (la' * t) ^ (k - j) * (la' ^ j * x)‖ ≤
        ‖la'‖ ^ k * ‖x‖ := by
    intro j hj x
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul]
    have h1 := ultrametric_norm_natCast_le_one (K := K) ((m - j).choose (k - j))
    have h2 : (‖la'‖ * ‖t‖) ^ (k - j) ≤ ‖la'‖ ^ (k - j) :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) ht) _
    have e4 : ‖la'‖ ^ k = ‖la'‖ ^ (k - j) * ‖la'‖ ^ j := by rw [← pow_add]; congr 1; omega
    rw [e4]
    have h3 : 0 ≤ (‖la'‖ * ‖t‖) ^ (k - j) := by positivity
    calc ‖(((m - j).choose (k - j) : ℕ) : K)‖ * (‖la'‖ * ‖t‖) ^ (k - j) * (‖la'‖ ^ j * ‖x‖)
        ≤ 1 * ‖la'‖ ^ (k - j) * (‖la'‖ ^ j * ‖x‖) := by gcongr
      _ = ‖la'‖ ^ (k - j) * ‖la'‖ ^ j * ‖x‖ := by ring
  set W0 := ∑ j ∈ Finset.range (k + 1), (((m - j).choose (k - j) : ℕ) : K) *
      (la' * t) ^ (k - j) * (la' ^ j * χ.coeff (m - j)) with hW0
  set W := ∑ j ∈ Finset.range (k + 1), (((m - j).choose (k - j) : ℕ) : K) *
      (la' * t) ^ (k - j) * (la' ^ j * χ'.coeff (m - j)) with hW
  have hW0b : ‖W0‖ ≤ ‖la'‖ ^ k :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj =>
      (hterm j hj _).trans (by
        have := hχint (m - j)
        calc ‖la'‖ ^ k * ‖χ.coeff (m - j)‖ ≤ ‖la'‖ ^ k * 1 := by gcongr
          _ = _ := mul_one _)
  have hWW0 : ‖W - W0‖ ≤ ε0 * ‖la'‖ ^ k := by
    rw [hW, hW0, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [← mul_sub, ← mul_sub]
    refine ((hterm j hj _)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hχ (m - j)) (by positivity)
  have hE : sla' ^ k * τK (χ.coeff (m - k)) - W0 = v ^ k * (W - W0) + (v ^ k - 1) * W0 := by
    have hs : sla' ^ k * τK (χ.coeff (m - k)) = v ^ k * W := by
      rw [hτχ, ← mul_assoc, ← mul_pow, mul_comm sla' c, hcv, mul_pow, mul_assoc, hT]
    rw [hs]
    ring
  rw [hE]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_pow, hv1, one_pow, one_mul]
    exact hWW0.trans (mul_le_mul_of_nonneg_right hεe (by positivity))
  · rw [norm_mul]
    exact mul_le_mul hvk hW0b (norm_nonneg _) (le_trans hε0 hεe)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
