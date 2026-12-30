import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.DerivationConstants
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.OrthonormalBasis

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem hasDividedPowerBound_gaussPartialDeriv_eval (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (j : Fin S.g)
    (P : MvPolynomial (Fin S.g) S.C') : hasDividedPowerBound (gaussPartialDeriv S hD j)
      (MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P) ‖MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P‖ := by
  have h0 : 0 ≤ mvPolynomialGaussNorm P := by rw [← norm_eval_gaussFieldVariable]; exact norm_nonneg _
  rw [norm_eval_gaussFieldVariable, MvPolynomial.eval₂_eq']
  refine hasDividedPowerBound_sum _ _ _ h0 fun m hm => ⟨bd_eig _ (y := gaussFieldVariable₂ S j) (by simp [gaussDerivation_variable]) (norm_gaussFieldVariable S j)
    (mono_eig _ _ j (gaussDerivation_variable S hD j) _ (gaussDerivation_constant S hD j _) m), ?_⟩
  rw [norm_mul, norm_prod]
  simp only [norm_pow, norm_gaussFieldVariable, one_pow, Finset.prod_const_one, mul_one]
  exact norm_coeff_le_mvPolynomialGaussNorm_of_mem_support P m hm

theorem hasDividedPowerBound_gaussPartialDeriv (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (j : Fin S.g)
    (w : S.FF0) : hasDividedPowerBound (gaussPartialDeriv S hD j) w ‖w‖ := by
  have h1 : ∀ (n : ℕ) (a : S.FF0), ‖(gaussPartialDeriv S hD j)^[n] a‖ ≤ ‖a‖ := by
    intro n a
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ ih
      change ‖(S.y j)⁻¹ * D j _‖ ≤ _
      rw [norm_mul, norm_inv, norm_gaussVariable, inv_one, one_mul]
      exact (norm_logDerivation_le_and_mem_FF0 S hD j (Subtype.coe_prop _)).1
  intro n
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨P, Q, h⟩ := exists_rational_approx_gaussField S w (half_pos he)
  set a := MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) P / MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) Q
  have h2 := hasDividedPowerBound_div _ (hasDividedPowerBound_gaussPartialDeriv_eval S hD j P) (hasDividedPowerBound_gaussPartialDeriv_eval S hD j Q) n
  have h3 : (gaussPartialDeriv S hD j)^[n] w = (gaussPartialDeriv S hD j)^[n] a + (gaussPartialDeriv S hD j)^[n] (w - a) := by
    rw [← derivation_iterate_add, add_sub_cancel]
  have h4 : ‖a‖ ≤ ‖w‖ + ‖w - a‖ := by
    simpa using norm_sub_le w (w - a)
  have h5 := IsUltrametricDist.norm_natCast_le_one S.FF0 n.factorial
  have h6 := norm_nonneg ((n.factorial : ℕ) : S.FF0)
  have h7 := h1 n (w - a)
  have h8 := norm_add_le ((gaussPartialDeriv S hD j)^[n] a) ((gaussPartialDeriv S hD j)^[n] (w - a))
  rw [h3]
  nlinarith [norm_nonneg (w - a)]

theorem mem_constants_of_gaussPartialDeriv_eq_zero (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (v : S.FF0)
    (hv : ∀ j, gaussPartialDeriv S hD j v = 0) : (v : CC) ∈ S.C' := by
  classical
  change (v : CC) ∈ (S.C' : Set CC)
  rw [← S.C'_closed.closure_eq, Metric.mem_closure_iff]
  intro e he
  obtain ⟨P, Q, h⟩ := exists_rational_approx_gaussField S v he
  by_cases h0 : MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) Q = 0
  · rw [h0, div_zero, sub_zero] at h
    exact ⟨0, S.C'.zero_mem, by rw [dist_zero_right]; exact h⟩
  obtain ⟨m0, hm0⟩ := exists_mvPolynomialGaussNorm_eq_norm_coeff Q
  have hq : ‖MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) Q‖ = ‖constantsInclusionGaussField S (Q.coeff m0)‖ :=
    (norm_eval_gaussFieldVariable S Q).trans hm0
  have hpos : 0 < ‖constantsInclusionGaussField S (Q.coeff m0)‖ := by rw [← hq]; exact norm_pos_iff.2 h0
  have hne : constantsInclusionGaussField S (Q.coeff m0) ≠ 0 := norm_pos_iff.1 hpos
  have hm : m0 ∈ P.support ∪ Q.support := Finset.mem_union_right _
    (CompatibilityTheory.MvPolynomial.mem_support_iff.2 fun hz => hne (by rw [hz, map_zero]))
  have h1 := norm_coeff_le_norm_sum_monomials (gaussPartialDeriv S hD) (gaussFieldVariable₂ S) (gaussDerivation_variable S hD) (norm_gaussFieldVariable S) (hasDividedPowerBound_gaussPartialDeriv S hD)
    (fun m => v * constantsInclusionGaussField S (Q.coeff m) - constantsInclusionGaussField S (P.coeff m))
    (fun m j => by simp [gaussDerivation_constant, hv]) Finset.univ (P.support ∪ Q.support) (by simp) m0 hm
  have hs : ∀ (T : MvPolynomial (Fin S.g) S.C'), T.support ⊆ P.support ∪ Q.support →
      ∑ m ∈ P.support ∪ Q.support, constantsInclusionGaussField S (T.coeff m) * ∏ i, gaussFieldVariable₂ S i ^ m i =
        MvPolynomial.eval₂ (constantsInclusionGaussField S) (gaussFieldVariable₂ S) T := fun T hT => by
    rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
    exact (Finset.sum_subset hT fun m _ hm => by
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]).symm
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  rw [hs P Finset.subset_union_left, hs Q Finset.subset_union_right] at h1
  refine ⟨_, (P.coeff m0 / Q.coeff m0).2, ?_⟩
  rw [dist_eq_norm]
  change ‖v - constantsInclusionGaussField S (P.coeff m0 / Q.coeff m0)‖ < e
  rw [map_div₀, sub_div' hne, norm_div]
  rw [sub_div' h0, norm_div, hq] at h
  exact lt_of_le_of_lt (by gcongr) h

theorem derivation_kernel_constants : DerivationKernelConstants := by
  intro p _ CC _ _ _ _ _ S D hD v hv h0
  have hle : S.FF0 ≤ S.FF := coe_FF0_subset_FF S
  have hint : IsIntegral S.FF0 v := by
    have hv' : v ∈ (IntermediateField.adjoin S.FF0 {S.x} : Set CC) := by
      rw [← coe_FF_eq_adjoin_x]; exact hv
    have := IntermediateField.adjoin.finiteDimensional (gaussFieldSetting_isIntegral_generator S)
    exact (IntermediateField.coe_isIntegral_iff
      (x := (⟨v, hv'⟩ : IntermediateField.adjoin S.FF0 {S.x}))).2 (IsIntegral.of_finite _ _)
  set q := minpoly S.FF0 v with hq
  have hpow : ∀ j (n : ℕ), D j (v ^ n) = 0 := fun j n => by
    induction n with
    | zero => rw [pow_zero]; exact logDerivation_apply_one hD j
    | succ n ih => rw [pow_succ, isLogDerivations_mul hD j (S.FF.pow_mem hv n) hv, ih, h0]; ring
  have hco : ∀ j n, gaussPartialDeriv S hD j (q.coeff n) = 0 := by
    intro j
    set r : Polynomial S.FF0 :=
      ∑ n ∈ Finset.range (q.natDegree + 1), Polynomial.monomial n (gaussPartialDeriv S hD j (q.coeff n)) with hr
    have hrc : ∀ n, r.coeff n = gaussPartialDeriv S hD j (q.coeff n) := fun n => by
      simp only [hr, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs with h
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hrv : Polynomial.aeval v r = 0 := by
      have e := congrArg (D j) (minpoly.aeval S.FF0 v)
      rw [isLogDerivations_zero hD, Polynomial.aeval_eq_sum_range] at e
      change D j (∑ n ∈ Finset.range (q.natDegree + 1), ((q.coeff n : S.FF0) : CC) * v ^ n) = 0 at e
      rw [isLogDerivations_sum hD j _ _ (fun n _ =>
        S.FF.mul_mem (hle (Subtype.coe_prop _)) (S.FF.pow_mem hv n))] at e
      rw [hr, map_sum, ← mul_zero (S.y j)⁻¹, ← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.aeval_monomial]
      change (S.y j)⁻¹ * D j (q.coeff n) * v ^ n = (S.y j)⁻¹ * D j ((q.coeff n : CC) * v ^ n)
      rw [isLogDerivations_mul hD j (hle (Subtype.coe_prop _)) (S.FF.pow_mem hv n), hpow]
      ring
    have hr0 : r = 0 := by
      by_contra hne
      have h1 := minpoly.degree_le_of_ne_zero S.FF0 v hne hrv
      refine absurd h1 (not_le.2 ?_)
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      rw [hrc]
      rcases hn.eq_or_lt with h | h
      · rw [← h, (minpoly.monic hint).coeff_natDegree]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]
    intro n
    rw [← hrc, hr0, Polynomial.coeff_zero]
  have hC : ∀ n, ((q.coeff n : S.FF0) : CC) ∈ S.C' := fun n => mem_constants_of_gaussPartialDeriv_eq_zero S hD _ fun j => hco j n
  have halg : isAlgebraicOverSubfield S.C' v := ⟨q.map (algebraMap S.FF0 CC),
    (Polynomial.map_ne_zero_iff (algebraMap S.FF0 CC).injective).2 (minpoly.ne_zero hint),
    fun n => by rw [Polynomial.coeff_map]; exact hC n,
    by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ _⟩
  have := S.C'_algClosed
  have := IntermediateField.adjoin.finiteDimensional (isAlgebraicOverSubfield_iff_isIntegral.1 halg)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := S.C')
    (K := IntermediateField.adjoin S.C' {v})).2
    ⟨v, IntermediateField.mem_adjoin_simple_self _ v⟩
  have e := congrArg Subtype.val hc
  change (c : CC) = v at e
  rw [← e]; exact c.2

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
