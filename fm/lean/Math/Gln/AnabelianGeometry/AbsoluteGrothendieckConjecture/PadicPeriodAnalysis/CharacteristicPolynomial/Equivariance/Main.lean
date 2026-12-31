import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Equivariance.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]

theorem delta_twist (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ) (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (hτK : ∀ f, τK (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) f) = algebraMap _ _ (τ f))
    (c : polyradiusTateAlgebra C' g ρ) (hc : ∀ f, τ (D f) = c * D (τ f)) (x : tateGaussField C' g ρ) :
    τK (gaussFieldDerivation D hD x) =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) c * gaussFieldDerivation D hD (τK x) := by
  have hR : ∀ f : polyradiusTateAlgebra C' g ρ, τK (gaussFieldDerivation D hD (algebraMap _ _ f)) =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) c *
        gaussFieldDerivation D hD (τK (algebraMap _ _ f)) := by
    intro f
    rw [gaussFieldDerivation_alg, hτK, hτK, gaussFieldDerivation_alg, hc, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  have hB : algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hyB : algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a /
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b *
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a := div_mul_cancel₀ _ hB
  generalize algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a /
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b = y at hyB ⊢
  have hτB : τK (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b) ≠ 0 := (map_ne_zero τK).mpr hB
  refine mul_right_cancel₀ hτB ?_
  have f1 := congrArg τK (gaussFieldDerivation_mul D hD y (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b))
  rw [map_add τK, map_mul τK, map_mul τK] at f1
  have f2 := gaussFieldDerivation_mul D hD (τK y) (τK (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b))
  have f3 := hR a
  rw [← hyB, map_mul τK] at f3
  have f4 := hR b
  linear_combination -f1 + f3 + algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) c * f2 - τK y * f4

namespace gaussPointOperatorData

variable {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

def semilinearGaussExtension (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) :
    (Fin n → tateGaussField C' g ρ) →+ (Fin n → tateGaussField C' g ρ) where
  toFun v := ∑ j, τK (v j) • X.ι (R (X.col j))
  map_zero' := by simp
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]

theorem semilinearGaussExtension_apply (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) (v : Fin n → tateGaussField C' g ρ) :
    X.semilinearGaussExtension τK R v = ∑ j, τK (v j) • X.ι (R (X.col j)) := rfl

theorem semilinearGaussExtension_smul (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) (a : tateGaussField C' g ρ)
    (v : Fin n → tateGaussField C' g ρ) : X.semilinearGaussExtension τK R (a • v) = τK a • X.semilinearGaussExtension τK R v := by
  simp only [semilinearGaussExtension_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]

theorem gaussFieldInclusion_sum {κ : Type*} (s : Finset κ) (F : κ → Fin n → polyradiusTateAlgebra C' g ρ) :
    X.ι (∑ j ∈ s, F j) = ∑ j ∈ s, X.ι (F j) := by
  funext i; simp [ι, Finset.sum_apply, map_sum]

theorem gaussFieldInclusion_sub (v w : Fin n → polyradiusTateAlgebra C' g ρ) : X.ι (v - w) = X.ι v - X.ι w := by
  funext i; simp [ι]

theorem eq_sum_smul_col_of_mulVec_eq {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) :
    w = ∑ j, w j • X.col j := by
  conv_lhs => rw [← hw]
  funext l
  simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]

theorem semilinearGaussExtension_mem (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ))
    (hRm : ∀ w, X.e.mulVec w = w → X.e.mulVec (R w) = R w) (v : Fin n → tateGaussField C' g ρ) :
    X.semilinearGaussExtension τK R v ∈ X.V := by
  rw [semilinearGaussExtension_apply]
  exact X.V.sum_mem fun j _ => X.V.smul_mem _ (X.ι_mem (hRm _ (X.col_mem j)))

theorem semilinearGaussExtension_ι (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ)
    (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (hτK : ∀ f, τK (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) f) = algebraMap _ _ (τ f))
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ))
    (hsemi : ∀ f w, X.e.mulVec w = w → R (f • w) = τ f • R w)
    {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) :
    X.semilinearGaussExtension τK R (X.ι w) = X.ι (R w) := by
  conv_rhs => rw [X.eq_sum_smul_col_of_mulVec_eq hw]
  rw [map_sum, gaussFieldInclusion_sum, semilinearGaussExtension_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsemi _ _ (X.col_mem j), ι_smul, ← hτK]
  rfl

theorem Ut_smul_iota_leibniz (a : tateGaussField C' g ρ) {w : Fin n → polyradiusTateAlgebra C' g ρ}
    (hw : X.e.mulVec w = w) : X.GaussFieldExtendedOperator (a • X.ι w) = X.δ a • X.ι w + a • X.ι (X.U w) := by
  rw [X.Ut_smul_leibniz a (X.ι_mem hw), X.Ut_iota_eq_iota_U hw]

theorem Ut_twisted_intertwine_of_mem_V (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ)
    (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ)
    (hτK : ∀ f, τK (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) f) = algebraMap _ _ (τ f))
    (R : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) (c t : C')
    (hRm : ∀ w, X.e.mulVec w = w → X.e.mulVec (R w) = R w)
    (hsemi : ∀ f w, X.e.mulVec w = w → R (f • w) = τ f • R w)
    (hRU : ∀ w, X.e.mulVec w = w →
      R (X.U w) = tateConst ρ c • (X.U (R w) - tateConst ρ t • R w))
    (hc : ∀ f, τ (X.D f) = tateConst ρ c * X.D (τ f))
    {v : Fin n → tateGaussField C' g ρ} (hv : v ∈ X.V) :
    X.semilinearGaussExtension τK R (X.GaussFieldExtendedOperator v) =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ c) • X.GaussFieldExtendedOperator (X.semilinearGaussExtension τK R v) -
      (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ c) *
        algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ t)) • X.semilinearGaussExtension τK R v := by
  have hδ : ∀ x, τK (X.δ x) =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ c) * X.δ (τK x) :=
    delta_twist X.D X.D_leib τ τK hτK _ hc
  have hRc : ∀ j, X.e.mulVec (R (X.col j)) = R (X.col j) := fun j => hRm _ (X.col_mem j)
  have hL : X.GaussFieldExtendedOperator (∑ j, v j • X.ι (X.col j)) =
      ∑ j, (X.δ (v j) • X.ι (X.col j) + v j • X.ι (X.U (X.col j))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => X.Ut_smul_iota_leibniz _ (X.col_mem j)
  have hR2 : X.GaussFieldExtendedOperator (X.semilinearGaussExtension τK R v) =
      ∑ j, (X.δ (τK (v j)) • X.ι (R (X.col j)) + τK (v j) • X.ι (X.U (R (X.col j)))) := by
    rw [semilinearGaussExtension_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => X.Ut_smul_iota_leibniz _ (hRc j)
  conv_lhs => rw [X.sum_col_of_mem hv, hL]
  rw [hR2, semilinearGaussExtension_apply X τK R v, map_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, X.semilinearGaussExtension_smul, X.semilinearGaussExtension_smul, X.semilinearGaussExtension_ι τ τK hτK R hsemi (X.col_mem j),
    X.semilinearGaussExtension_ι τ τK hτK R hsemi (X.U_mem _ (X.col_mem j)), hRU _ (X.col_mem j), ι_smul,
    gaussFieldInclusion_sub, ι_smul, hδ]
  module

end gaussPointOperatorData

open gaussPointOperatorData in
theorem gaussPointEquivariance_thm : gaussPointEquivariance := by
  intro C' _ _ _ g ρ _ n m X τ τK hτK hτKn R Rinv c t hc1 ht1 hRm hRim hRRi hRiR hsemi hRU hc b A hst k
  set Cc := algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ c) with hCc
  set Tt := algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ t) with hTt
  have hCn : ‖Cc‖ = 1 := (norm_algebraMap_tateConst ρ c).trans hc1
  have hTn : ‖Tt‖ ≤ 1 := (norm_algebraMap_tateConst ρ t).trans_le ht1
  have hC0 : Cc ≠ 0 := norm_ne_zero_iff.mp (by rw [hCn]; exact one_ne_zero)
  set M' : Matrix (Fin m) (Fin m) (tateGaussField C' g ρ) :=
    Cc⁻¹ • (A.map Subtype.val).map τK + Tt • 1 with hM'
  have hM1 : ∀ i j, ‖M' i j‖ ≤ 1 := by
    intro i j
    simp only [hM', Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_inv, hCn, hτKn, inv_one, one_mul]
      exact (A i j).2
    · rw [norm_mul]
      refine mul_le_one₀ hTn (norm_nonneg _) ?_
      rw [Matrix.one_apply]
      split_ifs <;> simp
  set A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) :=
    Matrix.of fun i j => ⟨M' i j, hM1 i j⟩ with hA'
  have hA'M : A'.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)).subtype = M' := by
    ext i j; rfl
  set b' : Fin m → (Fin n → tateGaussField C' g ρ) := fun j => X.semilinearGaussExtension τK R (b j) with hb'
  have hbV : ∀ j, b j ∈ X.V := fun j => hst.2.1 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hRRt : ∀ v ∈ X.V, X.semilinearGaussExtension τK R (X.semilinearGaussExtension τK.symm Rinv v) = v := by
    intro v hv
    rw [semilinearGaussExtension_apply X τK.symm Rinv v, map_sum]
    conv_rhs => rw [X.sum_col_of_mem hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [X.semilinearGaussExtension_smul, X.semilinearGaussExtension_ι τ τK hτK R hsemi (hRim _ (X.col_mem j)),
      hRRi _ (X.col_mem j), τK.apply_symm_apply]
  have hspan : Submodule.span (tateGaussField C' g ρ) (Set.range b') = X.V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact X.semilinearGaussExtension_mem τK R hRm _
    · intro v hv
      have hw : X.semilinearGaussExtension τK.symm Rinv v ∈ Submodule.span (tateGaussField C' g ρ) (Set.range b) := by
        rw [hst.2.1]; exact X.semilinearGaussExtension_mem τK.symm Rinv hRim _
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
      rw [← hRRt v hv, ← ha, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [X.semilinearGaussExtension_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent (tateGaussField C' g ρ) b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, X.finrank_V,
      Fintype.card_fin]
  have hUt : ∀ j, X.GaussFieldExtendedOperator (b' j) = ∑ i, (A' i j : tateGaussField C' g ρ) • b' i := by
    intro j
    have h1 := X.Ut_twisted_intertwine_of_mem_V τ τK hτK R c t hRm hsemi hRU hc (hbV j)
    rw [hst.2.2 j, map_sum] at h1
    simp only [X.semilinearGaussExtension_smul] at h1
    have hU : X.GaussFieldExtendedOperator (b' j) = Cc⁻¹ • (∑ i, τK (A i j : tateGaussField C' g ρ) • b' i + (Cc * Tt) • b' j) := by
      rw [h1, sub_add_cancel, smul_smul, inv_mul_cancel₀ hC0, one_smul]
    rw [hU]
    change _ = ∑ i, M' i j • b' i
    simp only [hM', Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
      mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    congr 1
    rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  have hst' : X.IsStable b' A' := ⟨hli, hspan, hUt⟩
  have hind := X.indep ⟨X.ε0, X.ε0_nn⟩ le_rfl hst' hst
  have hk := congrArg (fun p => Polynomial.coeff p k) hind
  simp only [Polynomial.coeff_map] at hk
  rw [Ideal.Quotient.eq] at hk
  have hk' : ‖((A'.charpoly.coeff k - A.charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) :
      tateGaussField C' g ρ)‖ ≤ X.ε0 := hk
  rw [← hA'M, Matrix.charpoly_map, Polynomial.coeff_map]
  simpa using hk'

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
