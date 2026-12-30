import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.PolynomialShiftStatement

noncomputable section

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def normIntegralPolynomials : Subring K[X] where
  carrier := {f | ∀ n, ‖f.coeff n‖ ≤ 1}
  zero_mem' := by intro n; simp
  one_mem' := by
    intro n; rw [coeff_one]; split_ifs <;> simp
  add_mem' := by
    intro a b ha hb n
    rw [coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha n) (hb n))
  neg_mem' := by
    intro a ha n; rw [coeff_neg, norm_neg]; exact ha n
  mul_mem' := by
    intro a b ha hb n
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)

theorem norm_charpoly_coeff_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ∀ n, ‖A.charpoly.coeff n‖ ≤ 1 := by
  have hmem : ∀ i j, A.charmatrix i j ∈ (normIntegralPolynomials : Subring K[X]) := by
    intro i j n
    by_cases h : i = j
    · subst h
      rw [Matrix.charmatrix_apply_eq, coeff_sub, coeff_X, coeff_C, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · split_ifs <;> simp
      · rw [norm_neg]
        split_ifs
        · exact hA i i
        · simp
    · rw [Matrix.charmatrix_apply_ne _ _ _ h, coeff_neg, norm_neg, coeff_C]
      split_ifs
      · exact hA i j
      · simp
  have : A.charpoly ∈ (normIntegralPolynomials : Subring K[X]) := by
    unfold Matrix.charpoly
    rw [Matrix.det_apply]
    refine Subring.sum_mem _ fun σ _ => ?_
    refine Subring.zsmul_mem _ ?_ _
    exact Subring.prod_mem _ fun i _ => hmem _ _
  exact this

theorem charpoly_smul_add_scalar_comp {m : ℕ} (B : Matrix (Fin m) (Fin m) K) (a t : K) :
    (Matrix.charpoly (a • B + t • (1 : Matrix (Fin m) (Fin m) K))).comp (C a * X + C t) =
      C (a ^ m) * B.charpoly := by
  unfold Matrix.charpoly
  rw [← coe_compRingHom_apply, RingHom.map_det]
  have : (compRingHom (C a * X + C t)).mapMatrix (a • B + t • (1 : Matrix (Fin m) (Fin m) K)).charmatrix =
      C a • B.charmatrix := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        coe_compRingHom_apply, sub_comp, X_comp, C_comp]
      rw [C_add, C_mul]
      ring
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ h,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero,
        add_zero, coe_compRingHom_apply, neg_comp, C_comp]
      rw [C_mul]
      ring
  rw [this, Matrix.det_smul, Fintype.card_fin, ← C_pow]

theorem coeff_comp_C_mul_X₂ (q : K[X]) (a : K) (n : ℕ) : (q.comp (C a * X)).coeff n = a ^ n * q.coeff n := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial i b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

theorem ultrametric_norm_natCast_le_one (n : ℕ) : ‖(n : K)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) n

theorem charpolyShiftCongruence_thm : charpolyShiftCongruence := by
  intro K _ _ m A τK c t la' sla' v ε0 e hA hτ hc hcv hv ht hsl hla hε0 hεe hχ k hk1 hkm
  set χ := A.charpoly with hχdef
  set χ' := (c⁻¹ • A.map τK + t • (1 : Matrix (Fin m) (Fin m) K)).charpoly with hχ'def
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hla0 : 0 < ‖la'‖ := lt_of_lt_of_le one_pos hla
  set T := (taylor t χ').coeff (m - k) with hTdef
  have hτχ : τK (χ.coeff (m - k)) = c ^ k * T := by
    have hcomp := charpoly_smul_add_scalar_comp (A.map τK) c⁻¹ t
    rw [← hχ'def] at hcomp
    have hmap : (A.map τK).charpoly = χ.map (τK : K →+* K) := Matrix.charpoly_map A (τK : K →+* K)
    rw [hmap] at hcomp
    have h1 : (χ'.comp (C c⁻¹ * X + C t)).coeff (m - k) =
        (C (c⁻¹ ^ m) * χ.map (τK : K →+* K)).coeff (m - k) := by rw [hcomp]
    rw [show C c⁻¹ * X + C t = (X + C t).comp (C c⁻¹ * X) by simp [add_comp], ← comp_assoc,
      ← taylor_apply, coeff_comp_C_mul_X₂, coeff_C_mul, coeff_map, ← hTdef] at h1
    have h2 : c ^ m * (c⁻¹ ^ (m - k) * T) = c ^ m * (c⁻¹ ^ m * τK (χ.coeff (m - k))) := by
      rw [h1]; rfl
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
      pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg t]) _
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
  have hE : sla' ^ k * τK (χ.coeff (m - k)) - la' ^ k * χ.coeff (m - k) -
      ∑ j ∈ Finset.range k, (((m - j).choose (k - j) : ℕ) : K) * (la' * t) ^ (k - j) *
        (la' ^ j * χ.coeff (m - j)) = v ^ k * (W - W0) + (v ^ k - 1) * W0 := by
    have hs : sla' ^ k * τK (χ.coeff (m - k)) = v ^ k * W := by
      rw [hτχ, ← mul_assoc, ← mul_pow, mul_comm sla' c, hcv, mul_pow, mul_assoc, hT]
    rw [hs, hW0, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, pow_zero]
    push_cast
    ring
  rw [hE]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_pow, hv1, one_pow, one_mul]
    exact hWW0.trans (mul_le_mul_of_nonneg_right hεe (by positivity))
  · rw [norm_mul]
    exact mul_le_mul hvk hW0b (norm_nonneg _) (le_trans hε0 hεe)

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
