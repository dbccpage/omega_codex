import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.SubspaceIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.OperatorLeibniz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.FractionFieldBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.ChangeOfBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.PrincipalIdealDomain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.LatticeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Lattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Approximation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

theorem latticeOverSliceGaussField_of (hlat : latticeFactorizationGaussField) : latticeOverSliceGaussField := by
  intro C' _ _ _ _ _ g r hr0 hr1 c hc n m _ _ X hε0 hε1 F₁ _ _ _ j₁ J F' _ _ _ ι hj hd hsl hJ hι hden
    b A hst k
  have : Fact (∀ i : Fin g, 0 < (fun _ : Fin (g + 1) => r) i.succ) := ⟨fun _ => hr0⟩
  set κ := (sliceGaussFieldToCompletion ι hι).comp (gaussFieldToSliceGaussField J hJ) with hκdef
  have hκn : ∀ x, ‖κ x‖ = ‖x‖ := fun x => by
    rw [hκdef, RingHom.comp_apply, sliceGaussFieldToCompletion_norm, gaussFieldToSliceGaussField_norm]
  have hκJ : ∀ f, κ (algebraMap _ _ f) = ι (J f) := fun f => by
    rw [hκdef, RingHom.comp_apply, gaussFieldToSliceGaussField_alg, sliceGaussFieldToCompletion_alg]
  obtain ⟨D', hD', hD'le, hcomp⟩ := sliceTateDerivationExists_thm C' g (fun _ : Fin (g + 1) => r) c hc F₁ j₁ J F' ι κ
    hj hd hsl hJ hι hκn hκJ X.D X.D_leib X.ε0 X.ε0_nn X.D_le
  obtain ⟨D'', hD''⟩ : ∃ D'' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
      D'' = D' := ⟨D', rfl⟩
  subst hD''
  have hJD : ∀ a, J (X.D a) = D'' (J a) :=
    tateAlgebra_derivation_intertwine J X.D X.D_leib D'' ι (inj_iota ι hι) κ hκJ hcomp
  haveI := R1_domain F₁
  haveI := R1_pid F₁
  obtain ⟨hcz1, hcz2⟩ := charZero_tateAlgebra_and_tateGaussField J
  obtain ⟨hli1, hsp1⟩ := gaussFieldToSliceGaussField_stable X J hJ hst
  have hidem : X.e.map J * X.e.map J = X.e.map J := by rw [← Matrix.map_mul, X.e_idem]
  have htr : (X.e.map J).trace = (m : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) := by
    rw [matrix_trace_map_ringHom, X.e_tr, map_natCast]
  obtain ⟨w, hw, hwR, hli2, hsp2⟩ :=
    pid_basis (K := tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (X.e.map J) hidem htr
  have heq : (X.e.map J).map (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) =
      sliceIdempotentMatrix X J := by
    rw [Matrix.map_map]; rfl
  rw [heq] at hsp2
  set K2 := tateGaussField F₁ 1 (fun _ => (1 : ℝ))
  set b₁ : Fin m → (Fin n → K2) := fun j i => gaussFieldToSliceGaussField J hJ (b j i)
  set aw : Fin m → (Fin n → K2) := fun j i =>
    algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) K2 (w j i)
  have hb₁V : ∀ j, b₁ j ∈ LinearMap.range (sliceIdempotentMatrix X J).mulVecLin := fun j =>
    hsp1 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hex : ∀ j, ∃ cf : Fin m → K2, ∑ i, cf i • aw i = b₁ j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun K2).1 (hsp2 ▸ hb₁V j)
  choose G' hG' using hex
  set G : Matrix (Fin m) (Fin m) K2 := Matrix.of fun i j => G' j i
  have hG : ∀ j, b₁ j = ∑ i, G i j • aw i := fun j => (hG' j).symm
  have hGdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    have h1 : ∑ j, v j • b₁ j = 0 := by
      simp_rw [hG]
      rw [sum_smul_sum_matrix_smul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [this, zero_smul]
    exact funext (Fintype.linearIndependent_iff.1 hli1 v h1)
  obtain ⟨E, P, hE, hGP, hPdet⟩ := hlat F₁ F' ι hι hden m G hGdet
  obtain ⟨Q, hPQ, hQP⟩ := integralMatrixInvertibleOfDetNormOne_thm K2 m P hPdet
  set b₂ : Fin m → (Fin n → K2) := fun j => ∑ i, (P i j : K2) • b₁ i
  have hb₂ : ∀ j, b₂ j = fun l => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) K2
      ((∑ i, E i j • w i) l) := by
    intro j
    have h1 : b₂ j = ∑ i, (∑ l, G i l * (P l j : K2)) • aw i := by
      change ∑ l, (P l j : K2) • b₁ l = _
      simp_rw [hG]
      exact sum_smul_sum_matrix_smul _ _ _
    have h2 : ∀ i, ∑ l, G i l * (P l j : K2) =
        algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) K2 (E i j) := by
      intro i
      have := congrFun (congrFun hGP i) j
      simpa [Matrix.mul_apply] using this
    rw [h1]
    funext l
    simp only [h2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aw, map_sum, map_mul]
  set δ'' := gaussFieldDerivation D'' hD'
  have hδ : ∀ f : K2, ‖δ'' f‖ ≤ (⟨X.ε0, X.ε0_nn⟩ : NNReal) * ‖f‖ := fun f =>
    gaussFieldDerivation_le D'' hD' X.ε0 X.ε0_nn hD'le f
  have hδ1 : ∀ f : K2, ‖f‖ ≤ 1 → ‖δ'' f‖ ≤ 1 := fun f hf =>
    (hδ f).trans (mul_le_one₀ X.ε0_le (norm_nonneg _) hf)
  let A'' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring K2) := fun i j =>
    ⟨gaussFieldToSliceGaussField J hJ (A i j), by
      change ‖gaussFieldToSliceGaussField J hJ (A i j)‖ ≤ 1
      rw [gaussFieldToSliceGaussField_norm]; exact (A i j).2⟩
  have hU₁ : ∀ j, sliceExtendedOperator X J D'' hD' (b₁ j) = ∑ i, (A'' i j : K2) • b₁ i :=
    fun j => gaussFieldToSliceGaussField_Ut2 X J D'' hD' hJ hJD hst j
  obtain ⟨B, hB⟩ := exists_integral_matrix_changeOfBasis δ'' hδ1 (sliceExtendedOperator X J D'' hD') (LinearMap.range (sliceIdempotentMatrix X J).mulVecLin)
    (fun f v hv => sliceExtendedOperator_leib X J D'' hD' f v hv) b₁ hb₁V A'' hU₁ P Q hPQ
  obtain ⟨BK⟩ := nonempty_basis_range_idempotent_of_trace (sliceIdempotentMatrix X J) (sliceIdempotentMatrix_idem X J) (sliceIdempotentMatrix_trace X J)
  have hfr : Module.finrank K2 (LinearMap.range (sliceIdempotentMatrix X J).mulVecLin) = m := by
    rw [Module.finrank_eq_card_basis BK, Fintype.card_fin]
  have hsp₂ : Submodule.span K2 (Set.range b₂) = LinearMap.range (sliceIdempotentMatrix X J).mulVecLin := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by
        rintro _ ⟨j, rfl⟩
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb₁V i))
    · rw [← hsp1]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, rfl⟩
      have e1 : b₁ l = ∑ j, (Q j l : K2) • b₂ j := by
        change b₁ l = ∑ j, (Q j l : K2) • ∑ i, (P i j : K2) • b₁ i
        have h0 := sum_smul_sum_matrix_smul (fun j => (Q j l : K2)) (P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring K2).subtype) b₁
        simp only [Matrix.map_apply, Subring.coe_subtype] at h0
        rw [h0]
        have hPQf := congrArg (Matrix.map · (AbsoluteGrothendieck.ultrametricUnitBallSubring K2).subtype) hPQ
        simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hPQf
        rw [Finset.sum_eq_single l]
        · have := congrFun (congrFun hPQf l) l
          simp [Matrix.mul_apply] at this
          rw [this, one_smul]
        · intro i _ hil
          have := congrFun (congrFun hPQf i) l
          simp [Matrix.mul_apply, hil] at this
          rw [this, zero_smul]
        · simp
      rw [e1]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli₂ : LinearIndependent K2 b₂ := linearIndependent_of_span_eq_of_finrank _ hfr b₂ hsp₂
  have hU₂ : ∀ j, sliceExtendedOperator X J D'' hD' (b₂ j) = ∑ k, (B k j : K2) • b₂ k := hB
  have hind := norm_charpoly_coeff_sub_le_of_stableBases ⟨X.ε0, X.ε0_nn⟩ δ'' (gaussFieldDerivation_mul D'' hD') hδ
    (LinearMap.range (sliceIdempotentMatrix X J).mulVecLin) (sliceExtendedOperator X J D'' hD')
    (fun v hv => sliceExtendedOperator_mem X J D'' hD' v hv) (fun f v hv => sliceExtendedOperator_leib X J D'' hD' f v hv)
    hli1 hsp1 hU₁ hli₂ hsp₂ hU₂ k
  have hw'fix : ∀ j, (X.e.map J).mulVec (∑ i, E i j • w i) = ∑ i, E i j • w i := by
    intro j
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hw]
  choose y hy1 hy2 using fun j =>
    extendedOperatorPreservesSections_thm C' (g + 1) (fun _ => r) n m X F₁ J D'' hD' _ (hw'fix j)
  choose cc hcc using fun j => hwR (y j) (hy1 j)
  obtain ⟨B', hB'⟩ := coordinatesIntegralInBasis_thm (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) K2 n m w hli2 E hE
    (B.map (AbsoluteGrothendieck.ultrametricUnitBallSubring K2).subtype) (Matrix.of fun i j => cc j i) (fun j => by
      simp only [Matrix.map_apply, Matrix.of_apply, Subring.coe_subtype]
      rw [← hcc j, ← hy2 j]
      simp_rw [← hb₂]
      rw [← hb₂ j]
      exact (hU₂ j).symm)
  have hsubc : ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
      (M : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)),
      (M.charpoly.coeff k : F) = (M.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype).charpoly.coeff k := by
    intro F _ _ M
    rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  have hcB : (B.charpoly.coeff k : K2) =
      algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) K2 (B'.charpoly.coeff k) := by
    rw [hsubc, hB', Matrix.charpoly_map, Polynomial.coeff_map]
  have hcA : (A''.charpoly.coeff k : K2) =
      gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) := by
    have e1 : A''.map (AbsoluteGrothendieck.ultrametricUnitBallSubring K2).subtype =
        (A.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))).subtype).map (gaussFieldToSliceGaussField J hJ) := by
      ext i j; rfl
    rw [hsubc, e1, Matrix.charpoly_map, Polynomial.coeff_map, ← hsubc]
  refine ⟨B'.charpoly.coeff k, ?_, ?_⟩
  · rw [← norm_algebraMap_tateGaussField_eq_gaussNorm, ← hcB]
    exact (B.charpoly.coeff k).2
  · rw [← hcA, ← hcB]
    exact hind

theorem latticeOverSliceGaussField_thm : latticeOverSliceGaussField := latticeOverSliceGaussField_of latticeFactorizationGaussField_thm

theorem latticeOverSliceTate_thm : latticeOverSliceTate := latticeOverSliceTate_of latticeOverSliceGaussField_thm

theorem charpolyLatticeReductionModSmall_thm : charpolyLatticeReductionModSmall := charpolyLatticeReduction_of_sliceTateApproximation latticeOverSliceTate_thm sliceTateApproximation_thm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
