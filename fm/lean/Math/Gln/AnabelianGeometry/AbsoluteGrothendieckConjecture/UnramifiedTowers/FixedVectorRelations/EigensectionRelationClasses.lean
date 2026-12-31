import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.PointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.AdaptedBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FixedVectorRelations.ConstantRelations

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem ch_cl_of_coordinate_expansion (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) : holomorphicClosureProperties β := by
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  exact ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(holR_add_mul_derivative l1 r hr f g hf hg).1, (holR_add_mul_derivative l1 r hr f g hf hg).2.1, (holR_add_mul_derivative l1 r hr f g hf hg).2.2.1⟩⟩

theorem derivative_sum_eigensection_relation {ι : Type} (x : ι → CC) (f : ι → PowerSeries CC) (S : Finset ι) :
    derivative (R := CC) (∑ i ∈ S, es (-x i) * f i) = ∑ i ∈ S, es (-x i) * (derivative (R := CC) (f i) - C (x i) * f i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, eigensection_derivative_es]
  simp only [smul_eq_mul, map_neg]
  ring

theorem class_sum_eq_zero_of_sum_eq_zero (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {ι : Type} [Fintype ι] (x : ι → CC) (y : CC) (S : Finset ι) (hS : ∀ i, i ∈ S ↔ Eqv β y (x i))
    (f : ι → PowerSeries CC) (hf : ∀ i, Hol β (f i)) (e : ∑ i, es (-x i) * f i = 0) :
    ∑ i ∈ S, es (-x i) * f i = 0 := by
  have hc := ch_cl_of_coordinate_expansion hβ
  ext n
  rw [map_zero]
  induction n generalizing f with
  | zero =>
    have h1 := CurveHodgeTateWeights.RegularSingularSolutions.del_cls p CC io h β hio hβ ι x f hf e y S hS
    simpa [map_sum, eigensection_constantCoeff_es] using h1
  | succ n ih =>
    have h1 := ih (fun i => derivative (R := CC) (f i) - C (x i) * f i)
      (fun i => (holomorphicSubring hc).sub_mem (hol_deriv hc (hf i)) ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (hf i)))
      (by rw [← derivative_sum_eigensection_relation, e, map_zero])
    rw [← derivative_sum_eigensection_relation, coeff_derivative] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_add_one_ne_zero n)

theorem constant_relation_mem_span_eigensections (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {R r : ℕ} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (Φ : Matrix (Fin r) (Fin R) (PowerSeries CC)) (hΦ : ∀ j l, Hol β (Φ j l))
    {ι : Type} [Fintype ι] (x : ι → CC) (w : ι → Fin R → PowerSeries CC) (hw : ∀ i, w i ∈ KK β T δ (x i))
    (c : ι → CC) (e : ∑ i, c i • Φ *ᵥ (es (-x i) • w i) = 0) :
    ∑ i, c i • es (-x i) • w i ∈ Submodule.span (PowerSeries CC)
      {v : Fin R → PowerSeries CC | (∃ y : CC, v ∈ KK β T δ y) ∧ Φ *ᵥ v = 0} := by
  classical
  have hc := ch_cl_of_coordinate_expansion hβ
  let st : Setoid ι := ⟨fun i j => Eqv β (x i) (x j), ⟨fun i => exponentEqv_refl hc (x i),
    fun h1 => exponentEqv_symm hc h1, fun h1 h2 => exponentEqv_trans hc h1 h2⟩⟩
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk st)]
  refine Submodule.sum_mem _ fun q _ => ?_
  obtain ⟨i0, rfl⟩ := Quotient.exists_rep q
  set S := Finset.univ.filter (fun i => Quotient.mk st i = Quotient.mk st i0) with hSd
  have hS : ∀ i, i ∈ S ↔ Eqv β (x i0) (x i) := fun i => by
    rw [hSd, Finset.mem_filter, eq_comm, Quotient.eq]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨Finset.mem_univ _, h1⟩⟩
  have e1 : es (-x i0) * es (x i0) = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
  have h0 : Φ *ᵥ (∑ i ∈ S, c i • es (-x i) • w i) = 0 := by
    funext j
    have h1 := class_sum_eq_zero_of_sum_eq_zero hio hβ x (x i0) S hS (fun i => C (c i) * (Φ *ᵥ w i) j)
      (fun i => (holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) ((holomorphicSubring hc).sum_mem (t := Finset.univ) fun l _ =>
        (holomorphicSubring hc).mul_mem (hΦ j l) (((mem_KK_iff_isEig_and_dd_eq_zero hc T δ _ _).mp (hw i)).1.1 l))) (by
      have h2 := congrFun e j
      simp only [Finset.sum_apply, smul_eq_C_smul_vec, mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simpa only [mul_left_comm] using h2)
    simp only [mulVec_sum, Finset.sum_apply, smul_eq_C_smul_vec, mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_left_comm] using h1
  have h3 : ∑ i ∈ S, c i • es (-x i) • w i = es (-x i0) • es (x i0) • ∑ i ∈ S, c i • es (-x i) • w i := by
    rw [smul_smul, e1, one_smul]
  rw [h3]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x i0, ?_⟩, by rw [mulVec_smul, h0, smul_zero]⟩)
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨a, ha⟩ := exponentEqv_symm hc ((hS i).mp hi)
  obtain ⟨h4, h5⟩ := (mem_KK_iff_isEig_and_dd_eq_zero hc T δ _ _).mp (hw i)
  rw [smul_smul, ← expSeries_add₅, show x i0 + -x i = β a by rw [ha]; ring, mem_KK_iff_isEig_and_dd_eq_zero hc, ha, dd_series_smul, h5, mul_zero]
  exact ⟨isEig_es_smul hc h4 a, rfl⟩

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
