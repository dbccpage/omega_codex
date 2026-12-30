import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.OrthonormalBasis

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

def closedAdjoinUnramifiedGauss (A : GaussFieldArithmeticForm S) : Subring CC :=
  (Algebra.adjoin S.C' (unramifiedGaussField A : Set CC)).toSubring.topologicalClosure

theorem mem_closedAdjoin_of_mem_unramifiedGaussField (A : GaussFieldArithmeticForm S) {z : CC} (hz : z ∈ unramifiedGaussField A) : z ∈ closedAdjoinUnramifiedGauss A :=
  Subring.le_topologicalClosure _ (Algebra.subset_adjoin hz)

theorem mem_closedAdjoinUnramifiedGauss_of_mem_constants (A : GaussFieldArithmeticForm S) {z : CC} (hz : z ∈ S.C') : z ∈ closedAdjoinUnramifiedGauss A :=
  Subring.le_topologicalClosure _ (Subalgebra.algebraMap_mem _ (⟨z, hz⟩ : S.C'))

theorem R_geom (A : GaussFieldArithmeticForm S) {t : CC} (ht : t ∈ closedAdjoinUnramifiedGauss A) (h1 : ‖t‖ < 1) : (1 - t)⁻¹ ∈ closedAdjoinUnramifiedGauss A :=
  (Subring.isClosed_topologicalClosure _).mem_of_tendsto (hasSum_geometric_of_norm_lt_one h1)
    (Filter.Eventually.of_forall fun s => (closedAdjoinUnramifiedGauss A).sum_mem fun n _ => (closedAdjoinUnramifiedGauss A).pow_mem ht n)

theorem eval_mem_closedAdjoinUnramifiedGauss (A : GaussFieldArithmeticForm S) (P : MvPolynomial (Fin S.g) S.C') :
    MvPolynomial.eval₂ S.C'.subtype S.y P ∈ closedAdjoinUnramifiedGauss A := by
  rw [MvPolynomial.eval₂_eq']
  exact (closedAdjoinUnramifiedGauss A).sum_mem fun m _ => (closedAdjoinUnramifiedGauss A).mul_mem (mem_closedAdjoinUnramifiedGauss_of_mem_constants A (P.coeff m).2)
    ((closedAdjoinUnramifiedGauss A).prod_mem fun i _ => (closedAdjoinUnramifiedGauss A).pow_mem (mem_closedAdjoin_of_mem_unramifiedGaussField A (variable_mem_unramifiedGaussField A i)) _)

theorem inv_eval_mem_closedAdjoinUnramifiedGauss (A : GaussFieldArithmeticForm S) (Q : MvPolynomial (Fin S.g) S.C') :
    (MvPolynomial.eval₂ S.C'.subtype S.y Q)⁻¹ ∈ closedAdjoinUnramifiedGauss A := by
  by_cases h0 : MvPolynomial.eval₂ S.C'.subtype S.y Q = 0
  · rw [h0, inv_zero]; exact (closedAdjoinUnramifiedGauss A).zero_mem
  obtain ⟨m0, hm0⟩ := exists_mvPolynomialGaussNorm_eq_norm_coeff Q
  set c : CC := ((Q.coeff m0 : S.C') : CC) with hc
  set q : CC := MvPolynomial.eval₂ S.C'.subtype S.y Q with hq
  have hqc : ‖q‖ = ‖c‖ := (S.gauss Q).trans hm0
  have hcp : 0 < ‖c‖ := by rw [← hqc]; exact norm_pos_iff.2 h0
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcp
  have hk : ∀ m, m ∈ Q.support → ∃ k ∈ unramifiedImage A, ‖((Q.coeff m : S.C') : CC) / c - k‖ < 1 :=
    fun m hm => exists_mem_unramifiedImage_norm_sub_lt_one A _ (S.C'.div_mem (Q.coeff m).2 (Q.coeff m0).2) (by
      rw [norm_div, div_le_one hcp, ← hm0]; exact norm_coeff_le_mvPolynomialGaussNorm_of_mem_support Q m hm)
  choose! k hkK hkn using hk
  set q0 : CC := ∑ m ∈ Q.support, k m * ∏ i, S.y i ^ m i with hq0
  have hq0H : q0 ∈ unramifiedGaussField A := (unramifiedGaussField A).sum_mem fun m hm => (unramifiedGaussField A).mul_mem
    (unramifiedImage_le_unramifiedGaussField A (hkK m hm)) ((unramifiedGaussField A).prod_mem fun i _ => (unramifiedGaussField A).pow_mem (variable_mem_unramifiedGaussField A i) _)
  have hd : ‖q / c - q0‖ < 1 := by
    rw [hq, MvPolynomial.eval₂_eq', Finset.sum_div, hq0, ← Finset.sum_sub_distrib]
    refine ultrametric_norm_sum_lt₃ _ _ one_pos fun m hm => ?_
    have e : S.C'.subtype (Q.coeff m) * (∏ i, S.y i ^ m i) / c - k m * ∏ i, S.y i ^ m i =
        (((Q.coeff m : S.C') : CC) / c - k m) * ∏ i, S.y i ^ m i := by
      rw [Subfield.coe_subtype]; ring
    rw [e, norm_mul, norm_prod]
    simpa [norm_gaussVariable] using hkn m hm
  have hq1 : ‖q / c‖ = 1 := by rw [norm_div, hqc, div_self hcp.ne']
  have hn0 : 1 ≤ ‖q0‖ := by
    by_contra hn
    have := ultrametric_norm_add_lt₄ hd (not_le.1 hn)
    rw [sub_add_cancel, hq1] at this
    exact lt_irrefl _ this
  have hq00 : q0 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn0)
  have ht : ‖(q0 - q / c) * q0⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, norm_sub_rev, ← div_eq_mul_inv, div_lt_one (one_pos.trans_le hn0)]
    exact hd.trans_le hn0
  have hci : c⁻¹ ∈ closedAdjoinUnramifiedGauss A := mem_closedAdjoinUnramifiedGauss_of_mem_constants A (S.C'.inv_mem (Q.coeff m0).2)
  have hqi : q0⁻¹ ∈ closedAdjoinUnramifiedGauss A := mem_closedAdjoin_of_mem_unramifiedGaussField A ((unramifiedGaussField A).inv_mem hq0H)
  have htR : (q0 - q / c) * q0⁻¹ ∈ closedAdjoinUnramifiedGauss A := (closedAdjoinUnramifiedGauss A).mul_mem ((closedAdjoinUnramifiedGauss A).sub_mem (mem_closedAdjoin_of_mem_unramifiedGaussField A hq0H)
    (by rw [div_eq_mul_inv]; exact (closedAdjoinUnramifiedGauss A).mul_mem (eval_mem_closedAdjoinUnramifiedGauss A Q) hci)) hqi
  have e : q⁻¹ = c⁻¹ * q0⁻¹ * (1 - (q0 - q / c) * q0⁻¹)⁻¹ := by
    have : 1 - (q0 - q / c) * q0⁻¹ = q * c⁻¹ * q0⁻¹ := by field_simp; ring
    rw [this]; field_simp
  rw [e]
  exact (closedAdjoinUnramifiedGauss A).mul_mem ((closedAdjoinUnramifiedGauss A).mul_mem hci hqi) (R_geom A htR ht)

theorem FF0_R (A : GaussFieldArithmeticForm S) : (S.FF0 : Set CC) ⊆ closedAdjoinUnramifiedGauss A := by
  rw [S.FF0_eq]
  refine closure_minimal ?_ (Subring.isClosed_topologicalClosure _)
  intro a ha
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Subfield.mem_closure_iff.1 ha
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤
      (MvPolynomial.eval₂Hom S.C'.subtype S.y).range := by
    rw [Subring.closure_le]
    rintro _ (hk | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨_, hk⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨P, rfl⟩ := hle h1
  obtain ⟨Q, rfl⟩ := hle h2
  rw [div_eq_mul_inv]
  exact (closedAdjoinUnramifiedGauss A).mul_mem (eval_mem_closedAdjoinUnramifiedGauss A P) (inv_eval_mem_closedAdjoinUnramifiedGauss A Q)

theorem exists_orthonormal_basis_FF0_subset_unramifiedGaussField (A : GaussFieldArithmeticForm S) : ∃ m : Set CC, m ⊆ unramifiedGaussField A ∧ isOrthonormalOver S.C' m ∧
    (S.FF0 : Set CC) ⊆ closure (Submodule.span S.C' m : Set CC) := by
  obtain ⟨m, h1, h2, h3⟩ := exists_orthonormal_basis_unramifiedGaussField A
  refine ⟨m, h1, h2, (FF0_R A).trans (closure_minimal ?_ isClosed_closure)⟩
  intro z hz
  have hz' : z ∈ Subalgebra.toSubmodule (Algebra.adjoin S.C' (unramifiedGaussField A : Set CC)) := hz
  rw [Algebra.adjoin_eq_span] at hz'
  have hle : Submodule.span S.C' (Submonoid.closure (unramifiedGaussField A : Set CC) : Set CC) ≤
      (Submodule.span S.C' m).topologicalClosure := by
    rw [Submodule.span_le]
    intro w hw
    exact h3 ((Submonoid.closure_le (S := (unramifiedGaussField A).toSubring.toSubmonoid)).2 subset_rfl hw)
  exact hle hz'

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
