import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.LogSeries

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem b5_exp_split : ∃ g : PowerSeries K, exp K = 1 + X + X ^ 2 * g := by
  refine ⟨mk fun n => coeff (n + 2) (exp K), ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [coeff_X_pow_mul', coeff_X]
  · rw [map_add, map_add, coeff_X_pow_mul', if_pos (by omega), coeff_mk, coeff_one, if_neg (by omega),
      coeff_X, if_neg (by omega)]
    simp

theorem coeff_ex1_eq_of_lower_coeff_zero (c : PowerSeries K) (m : ℕ) (hm : 1 ≤ m) (hc : ∀ k < m, coeff k c = 0) :
    coeff m (ex1 c) = coeff m c := by
  obtain ⟨g, hg⟩ := b5_exp_split (K := K)
  have h0 : constantCoeff c = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hc 0 (by omega)
  have ha : HasSubst c := HasSubst.of_constantCoeff_zero' h0
  obtain ⟨d, hd⟩ := (X_pow_dvd_iff (n := m)).2 hc
  have e1 : (1 : PowerSeries K).subst c = 1 := by rw [← coe_substAlgHom ha, map_one]
  have e : ex1 c = 1 + c + c ^ 2 * g.subst c := by
    rw [ex1, hg, subst_add ha, subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, e1]
  have e2 : coeff m (c ^ 2 * g.subst c) = 0 := by
    rw [hd, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  rw [e, map_add, map_add, coeff_one, if_neg (by omega), zero_add, e2, add_zero]

variable [IsUltrametricDist K]

theorem b5_L_int (hAH : HasIntegralCoeffs₄ (ex1 (lg p fun _ : ℕ => (1 : K)))) {y : K} (hy : ‖y‖ ≤ 1) {m : ℕ}
    (hm : m ≠ 0) : HasIntegralCoeffs₄ (ex1 (b5_L p y m)) := by
  have hr : constantCoeff (rescale y (lg p fun _ : ℕ => (1 : K))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_logSeries_one]
  rw [b5_L, ex1_subst (HasSubst.X_pow hm) hr, ex1_rescale constantCoeff_logSeries_one]
  exact hasIntegralCoeffs₄_subst_X_pow (hasIntegralCoeffs₄_rescale hAH hy) hm

theorem b5_step (hAH : HasIntegralCoeffs₄ (ex1 (lg p fun _ : ℕ => (1 : K)))) (c : PowerSeries K) (m : ℕ)
    (hm : 1 ≤ m) (hc : ∀ k < m, coeff k c = 0) (he : HasIntegralCoeffs₄ (ex1 c)) :
    ‖coeff m c‖ ≤ 1 ∧ (∀ k < m + 1, coeff k (c - b5_L p (coeff m c) m) = 0) ∧
      HasIntegralCoeffs₄ (ex1 (c - b5_L p (coeff m c) m)) := by
  have hy : ‖coeff m c‖ ≤ 1 := by rw [← coeff_ex1_eq_of_lower_coeff_zero c m hm hc]; exact he m
  have hm0 : m ≠ 0 := by omega
  refine ⟨hy, ?_, ?_⟩
  · intro k hk
    rw [map_sub]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with h | h
    · rw [hc k h, b5_L_low _ hm0 k h, sub_zero]
    · subst h; rw [b5_L_lead _ hm0, sub_self]
  · have hL0 := b5_L_const (p := p) (coeff m c) hm0
    have hc0 : constantCoeff c = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hc 0 (by omega)
    have hn0 : constantCoeff (-b5_L p (coeff m c) m) = 0 := by rw [map_neg, hL0, neg_zero]
    have hLi := b5_L_int hAH hy hm0 (p := p)
    have hinv : ex1 (b5_L p (coeff m c) m) * ex1 (-b5_L p (coeff m c) m) = 1 := by
      rw [← ex1_add hL0 hn0, add_neg_cancel, ex1_zero₂]
    have hni := hasIntegralCoeffs_of_mul_eq_one hLi (ex1_const hL0) hinv
    rw [sub_eq_add_neg, ex1_add hc0 hn0]
    exact intP_mul₂ he hni

variable (p) in
def b5_R (c : PowerSeries K) : ℕ → PowerSeries K
  | 0 => c
  | k + 1 => b5_R c k - b5_L p (coeff (k + 1) (b5_R c k)) (k + 1)

variable (p) in
def b5_y (c : PowerSeries K) : ℕ → K
  | 0 => 0
  | k + 1 => coeff (k + 1) (b5_R p c k)

theorem b5_R_inv (hAH : HasIntegralCoeffs₄ (ex1 (lg p fun _ : ℕ => (1 : K)))) (c : PowerSeries K)
    (hc0 : constantCoeff c = 0) (he : HasIntegralCoeffs₄ (ex1 c)) (k : ℕ) :
    (∀ j < k + 1, coeff j (b5_R p c k) = 0) ∧ HasIntegralCoeffs₄ (ex1 (b5_R p c k)) ∧
      c = b5_R p c k + ∑ m ∈ Finset.range k, b5_L p (b5_y p c (m + 1)) (m + 1) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, he, by simp [b5_R]⟩
    rw [show j = 0 by omega, coeff_zero_eq_constantCoeff_apply]
    exact hc0
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨-, h4, h5⟩ := b5_step hAH (b5_R p c k) (k + 1) (by omega) h1 h2
    refine ⟨h4, h5, ?_⟩
    rw [Finset.sum_range_succ]
    show c = (b5_R p c k - b5_L p (coeff (k + 1) (b5_R p c k)) (k + 1)) +
      (∑ m ∈ Finset.range k, b5_L p (b5_y p c (m + 1)) (m + 1) +
        b5_L p (coeff (k + 1) (b5_R p c k)) (k + 1))
    nth_rewrite 1 [h3]
    ring

theorem b5_dec (hAH : HasIntegralCoeffs₄ (ex1 (lg p fun _ : ℕ => (1 : K)))) (c : PowerSeries K)
    (hc0 : constantCoeff c = 0) (he : HasIntegralCoeffs₄ (ex1 c)) :
    ∃ y : ℕ → K, (∀ m : ℕ, ‖y m‖ ≤ 1) ∧ ∀ N : ℕ,
      coeff N c = ∑ m ∈ Finset.range N, coeff N (b5_L p (y (m + 1)) (m + 1)) := by
  refine ⟨b5_y p c, fun m => ?_, fun N => ?_⟩
  · rcases m with _ | k
    · simp [b5_y]
    · obtain ⟨h1, h2, -⟩ := b5_R_inv hAH c hc0 he k
      exact (b5_step hAH (b5_R p c k) (k + 1) (by omega) h1 h2).1
  · obtain ⟨h1, -, h3⟩ := b5_R_inv hAH c hc0 he N
    conv_lhs => rw [h3]
    rw [map_add, h1 N (by omega), zero_add, map_sum]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
