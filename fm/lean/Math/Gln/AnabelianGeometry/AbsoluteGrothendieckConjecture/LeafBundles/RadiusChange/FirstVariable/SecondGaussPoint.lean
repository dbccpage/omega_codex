import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Main

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

theorem oneVarRadiusChange_at2 {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] [CharZero C']
    {g : ℕ} {ρ' : Fin g → ℝ} [Fact (∀ i, 0 < ρ' i)] {n m : ℕ} (Z' : gaussPointOperatorData (C' := C') ρ' n m)
    {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    (J' : polyradiusTateAlgebra C' g ρ' →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ' : ∀ f : polyradiusTateAlgebra C' g ρ', polyradiusGaussNorm (fun _ => (1 : ℝ)) (J' f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ' (f : MvPowerSeries (Fin g) C'))
    (D1 D2 : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hD2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b)
    (hD2le : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D2 f : MvPowerSeries (Fin 1) F₁) ≤
      Z'.ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (hJD' : ∀ a, J' (Z'.D a) = D2 (J' a))
    (σ : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hσ : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (σ f : MvPowerSeries (Fin 1) F₁) ≤
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (hΔ : ∀ f, D2 (σ f) = σ (D1 f))
    (E0 : Matrix (Fin n) (Fin n) (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))))
    (W : Fin n → Fin n → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (he : ∀ l j, J' (Z'.e l j) = σ (E0 l j)) (hU : ∀ j i, J' (Z'.U (Z'.col j) i) = σ (W j i))
    (v : Fin m → Fin n → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (B : Matrix (Fin m) (Fin m) (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))))
    (hB1 : ∀ i j, polyradiusGaussNorm (fun _ => (1 : ℝ)) (B i j : MvPowerSeries (Fin 1) F₁) ≤ 1)
    (hv : ∀ j, E0.mulVec (v j) = v j)
    (hcol : ∀ l, ∃ c : Fin m → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), (fun i => E0 i l) = ∑ j, c j • v j)
    (hB : ∀ j, E0.mulVec (fun i => D1 (v j i)) + ∑ l, v j l • W l = ∑ i, B i j • v i)
    {b' : Fin m → (Fin n → tateGaussField C' g ρ')} {A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ'))}
    (hst : Z'.IsStable b' A') (k : ℕ) :
    ‖gaussFieldToSliceGaussField J' hJ' (A'.charpoly.coeff k : tateGaussField C' g ρ') -
      algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
        ((B.map σ).charpoly.coeff k)‖ ≤ Z'.ε0 := by
  haveI := R1_domain F₁
  haveI := R1_pid F₁
  obtain ⟨hcz1, hcz2⟩ := charZero_tateAlgebra_and_tateGaussField J'
  set b₂ : Fin m → (Fin n → (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) := fun j l => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (v j l))
  have key : ∀ x : Fin n → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
      sliceExtendedOperator Z' J' D2 hD2 (fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (x i))) =
        fun l => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ ((E0.mulVec (fun i => D1 (x i)) + ∑ j, x j • W j) l)) := by
    intro x
    funext l
    simp only [sliceExtendedOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sliceIdempotentMatrix, Matrix.map_apply, he, hU,
      gaussFieldDerivation_alg, hΔ, map_add, map_sum, map_mul]
  set δ'' := gaussFieldDerivation D2 hD2
  have hδ : ∀ f : (tateGaussField F₁ 1 (fun _ => (1 : ℝ))), ‖δ'' f‖ ≤ (⟨Z'.ε0, Z'.ε0_nn⟩ : NNReal) * ‖f‖ := fun f =>
    gaussFieldDerivation_le D2 hD2 Z'.ε0 Z'.ε0_nn hD2le f
  let B2 : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) := fun i j =>
    ⟨algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (B i j)), by
      change ‖algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (B i j))‖ ≤ 1
      rw [norm_algebraMap_tateGaussField_eq_gaussNorm]; exact (hσ _).trans (hB1 i j)⟩
  have hU₂ : ∀ j, sliceExtendedOperator Z' J' D2 hD2 (b₂ j) = ∑ i, (B2 i j : (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) • b₂ i := by
    intro j
    change sliceExtendedOperator Z' J' D2 hD2 (fun l => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (v j l))) = _
    rw [key, hB j]
    funext l
    simp [B2, b₂, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
  set V2 := LinearMap.range (sliceIdempotentMatrix Z' J').mulVecLin
  have hcolsum : ∀ y : Fin n → (tateGaussField F₁ 1 (fun _ => (1 : ℝ))), (sliceIdempotentMatrix Z' J').mulVec y = ∑ l, y l • fun i => sliceIdempotentMatrix Z' J' i l := by
    intro y; funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hb₂V : ∀ j, b₂ j ∈ V2 := by
    intro j
    refine ⟨b₂ j, ?_⟩
    change (sliceIdempotentMatrix Z' J').mulVec (b₂ j) = b₂ j
    funext l
    have := congrFun (hv j) l
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [b₂, Matrix.mulVec, dotProduct, sliceIdempotentMatrix, Matrix.map_apply, he]
    rw [← this]
    simp [map_sum, map_mul]
  have hsp₂ : Submodule.span (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (Set.range b₂) = V2 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hb₂V j)
    · rintro _ ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, hcolsum]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      obtain ⟨c, hc⟩ := hcol l
      have : (fun i => sliceIdempotentMatrix Z' J' i l) = ∑ j, algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (c j)) • b₂ j := by
        funext i
        have := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp [sliceIdempotentMatrix, he, this, b₂, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨BK⟩ := nonempty_basis_range_idempotent_of_trace (sliceIdempotentMatrix Z' J') (sliceIdempotentMatrix_idem Z' J') (sliceIdempotentMatrix_trace Z' J')
  have hfr : Module.finrank (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) V2 = m := by
    rw [Module.finrank_eq_card_basis BK, Fintype.card_fin]
  have hli₂ : LinearIndependent (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) b₂ := linearIndependent_of_span_eq_of_finrank _ hfr b₂ hsp₂
  obtain ⟨hli1, hsp1⟩ := gaussFieldToSliceGaussField_stable Z' J' hJ' hst
  let A'' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) := fun i j =>
    ⟨gaussFieldToSliceGaussField J' hJ' (A' i j), by
      change ‖gaussFieldToSliceGaussField J' hJ' (A' i j)‖ ≤ 1
      rw [gaussFieldToSliceGaussField_norm]; exact (A' i j).2⟩
  have hU₁ : ∀ j, sliceExtendedOperator Z' J' D2 hD2 (fun i => gaussFieldToSliceGaussField J' hJ' (b' j i)) =
      ∑ i, (A'' i j : (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) • fun l => gaussFieldToSliceGaussField J' hJ' (b' i l) :=
    fun j => gaussFieldToSliceGaussField_Ut2 Z' J' D2 hD2 hJ' hJD' hst j
  have hind := norm_charpoly_coeff_sub_le_of_stableBases ⟨Z'.ε0, Z'.ε0_nn⟩ δ'' (gaussFieldDerivation_mul D2 hD2) hδ V2
    (sliceExtendedOperator Z' J' D2 hD2) (fun v hv => sliceExtendedOperator_mem Z' J' D2 hD2 v hv)
    (fun f v hv => sliceExtendedOperator_leib Z' J' D2 hD2 f v hv) hli1 hsp1 hU₁ hli₂ hsp₂ hU₂ k
  have hsubc : ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
      (M : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)),
      (M.charpoly.coeff k : F) = (M.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype).charpoly.coeff k := by
    intro F _ _ M
    rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  have hcA : (A''.charpoly.coeff k : (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) = gaussFieldToSliceGaussField J' hJ' (A'.charpoly.coeff k : tateGaussField C' g ρ') := by
    have e1 : A''.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype =
        (A'.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ')).subtype).map (gaussFieldToSliceGaussField J' hJ') := by
      ext i j; rfl
    rw [hsubc, e1, Matrix.charpoly_map, Polynomial.coeff_map, ← hsubc]
  have hcB : (B2.charpoly.coeff k : (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) = algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) ((B.map σ).charpoly.coeff k) := by
    have e1 : B2.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype = (B.map σ).map (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) := by
      ext i j; rfl
    rw [hsubc, e1, Matrix.charpoly_map, Polynomial.coeff_map]
  rw [← hcA, ← hcB]
  exact hind

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
