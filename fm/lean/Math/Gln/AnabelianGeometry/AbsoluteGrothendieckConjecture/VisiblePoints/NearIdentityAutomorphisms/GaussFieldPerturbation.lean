import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.SemilinearEmbedding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open MvPolynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem ultrametric_norm_mul_sub_mul_le₂ {a a' b b' : CC} {la : ℝ} (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (h1 : ‖a' - a‖ ≤ la)
    (h2 : ‖b' - b‖ ≤ la) : ‖a' * b' - a * b‖ ≤ la := by
  have e : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h1

theorem ultrametric_norm_pow_sub_pow_le₂ {a a' : CC} {la : ℝ} (h0 : 0 ≤ la) (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1)
    (h1 : ‖a' - a‖ ≤ la) (n : ℕ) : ‖a' ^ n - a ^ n‖ ≤ la := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ultrametric_norm_mul_sub_mul_le₂ ha (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha') ih h1

theorem ultrametric_norm_prod_sub_prod_le {ι : Type} (s : Finset ι) (a a' : ι → CC) {la : ℝ} (h0 : 0 ≤ la)
    (ha : ∀ i, ‖a i‖ ≤ 1) (ha' : ∀ i, ‖a' i‖ ≤ 1) (h1 : ∀ i, ‖a' i - a i‖ ≤ la) :
    ‖∏ i ∈ s, a' i - ∏ i ∈ s, a i‖ ≤ la := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine ultrametric_norm_mul_sub_mul_le₂ ?_ (ha' i) (h1 i) ih
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ha j

theorem norm_le_one_of_near_unit_ball {a a' : CC} {la : ℝ} (hl : la ≤ 1) (ha : ‖a‖ ≤ 1) (h : ‖a' - a‖ ≤ la) : ‖a'‖ ≤ 1 := by
  have e : a' = a + (a' - a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (h.trans hl))

theorem norm_eq_of_relative_dist_lt_one {a a' : CC} {la : ℝ} (hl : la < 1) (h : ‖a' - a‖ ≤ la * ‖a‖) : ‖a'‖ = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha
    simpa using h
  have hp := norm_pos_iff.2 ha
  have := norm_add_eq_left_of_norm_lt (x := a) (y := a' - a) (h.trans_lt (by nlinarith))
  rwa [add_sub_cancel] at this

theorem norm_div_sub_div_le_of_relative {a a' b b' : CC} {la : ℝ} (h0 : 0 ≤ la) (hl : la < 1) (h1 : ‖a' - a‖ ≤ la * ‖a‖)
    (h2 : ‖b' - b‖ ≤ la * ‖b‖) : ‖a' / b' - a / b‖ ≤ la * ‖a / b‖ := by
  have hn := norm_eq_of_relative_dist_lt_one hl h2
  by_cases hb : b = 0
  · have : b' = 0 := by rw [← norm_eq_zero, hn, hb, norm_zero]
    simp [hb, this]
  have hp := norm_pos_iff.2 hb
  have hb' : b' ≠ 0 := by rw [← norm_pos_iff, hn]; exact hp
  have e : a' / b' - a / b = (a' - a) / b' + -(a / b * ((b' - b) / b')) := by field_simp; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, norm_div, hn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hp.le
  · rw [norm_neg, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_div, hn, div_le_iff₀ hp]; exact h2

theorem norm_coeff_le_mvPolynomialGaussNorm₂ {C' : Subfield CC} {g : ℕ} (P : MvPolynomial (Fin g) C') (e : Fin g →₀ ℕ)
    (he : e ∈ P.support) : ‖((P.coeff e : C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
  have h : ‖((P.coeff e : C') : CC)‖₊ ≤ P.support.sup fun m => ‖((P.coeff m : C') : CC)‖₊ :=
    Finset.le_sup (f := fun m => ‖((P.coeff m : C') : CC)‖₊) he
  exact h

theorem gaussField_norm_variable_le_one (S : gaussFieldSetting p CC) (j : Fin S.g) : ‖S.y j‖ ≤ 1 := by
  have h := S.gauss (X j)
  rw [eval₂_X] at h
  rw [h, mvPolynomialGaussNorm, support_X, Finset.sup_singleton]
  simp

theorem norm_mvPolynomial_perturbed_eval_sub_le (S : gaussFieldSetting p CC) (t : Fin S.g → CC) {la : ℝ} (h0 : 0 ≤ la) (hl : la ≤ 1)
    (ht : ∀ j, ‖t j - S.y j‖ ≤ la) (P : MvPolynomial (Fin S.g) S.C') :
    ‖eval₂ S.C'.subtype t P - eval₂ S.C'.subtype S.y P‖ ≤ la * ‖eval₂ S.C'.subtype S.y P‖ := by
  have hg := S.gauss P
  have hn : 0 ≤ mvPolynomialGaussNorm P := hg ▸ norm_nonneg _
  rw [hg, eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h0 hn) fun e he => ?_
  rw [← mul_sub, norm_mul, mul_comm]
  refine mul_le_mul ?_ (norm_coeff_le_mvPolynomialGaussNorm₂ P e he) (norm_nonneg _) h0
  have ht1 : ∀ j, ‖t j‖ ≤ 1 := fun j => norm_le_one_of_near_unit_ball hl (gaussField_norm_variable_le_one S j) (ht j)
  refine ultrametric_norm_prod_sub_prod_le _ _ _ h0 (fun i => ?_) (fun i => ?_) fun i => ultrametric_norm_pow_sub_pow_le₂ h0 (gaussField_norm_variable_le_one S i) (ht1 i) (ht i) _
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (gaussField_norm_variable_le_one S i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht1 i)

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
