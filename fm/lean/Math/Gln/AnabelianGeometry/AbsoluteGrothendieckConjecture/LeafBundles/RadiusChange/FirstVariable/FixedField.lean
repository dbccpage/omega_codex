import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.LatticeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.SecondGaussPoint

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

theorem norm_sub_le_of_ultrametric₂ {K : Type} [NormedField K] [IsUltrametricDist K] (x y z : K) (ε : ℝ)
    (h1 : ‖x - y‖ ≤ ε) (h2 : ‖y - z‖ ≤ ε) : ‖x - z‖ ≤ ε := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem radius_change_one_variable_over_given_field {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] [CharZero C']
    {g : ℕ} {ρ ρ' : Fin g → ℝ} [Fact (∀ i, 0 < ρ i)] [Fact (∀ i, 0 < ρ' i)] {n m : ℕ}
    (Z : gaussPointOperatorData (C' := C') ρ n m) (Z' : gaussPointOperatorData (C' := C') ρ' n m)
    (hsub : polyradiusTateAlgebra C' g ρ ≤ polyradiusTateAlgebra C' g ρ')
    (he : ∀ l j, (Z'.e l j : MvPowerSeries (Fin g) C') = Z.e l j)
    (hU : ∀ j l, (Z'.U (Z'.col j) l : MvPowerSeries (Fin g) C') = Z.U (Z.col j) l)
    (hε : Z.ε0 = Z'.ε0)
    {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
    (J' : polyradiusTateAlgebra C' g ρ' →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ' : ∀ f : polyradiusTateAlgebra C' g ρ', polyradiusGaussNorm (fun _ => (1 : ℝ)) (J' f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ' (f : MvPowerSeries (Fin g) C'))
    (D1 D2 : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hD1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b) (hD2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b)
    (hyp124 : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D1 f : MvPowerSeries (Fin 1) F₁) ≤
      Z.ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (hD2le : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D2 f : MvPowerSeries (Fin 1) F₁) ≤
      Z'.ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (hJD : ∀ a, J (Z.D a) = D1 (J a)) (hJD' : ∀ a, J' (Z'.D a) = D2 (J' a))
    (σ : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hσ : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (σ f : MvPowerSeries (Fin 1) F₁) ≤ polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (hrel : ∀ f : polyradiusTateAlgebra C' g ρ, J' ⟨(f : MvPowerSeries (Fin g) C'), hsub f.2⟩ = σ (J f))
    (hΔ : ∀ f, D2 (σ f) = σ (D1 f))
    {b : Fin m → (Fin n → tateGaussField C' g ρ)} {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (hst : Z.IsStable b A)
    {b' : Fin m → (Fin n → tateGaussField C' g ρ')} {A' : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ'))}
    (hst' : Z'.IsStable b' A') (k : ℕ) (q : MvPowerSeries (Fin g) C')
    (hq : q ∈ polyradiusTateAlgebra C' g ρ) (hq' : q ∈ polyradiusTateAlgebra C' g ρ')
    (hqA : ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) ⟨q, hq⟩ - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤
      Z.ε0) :
    ‖algebraMap (polyradiusTateAlgebra C' g ρ') (tateGaussField C' g ρ') ⟨q, hq'⟩ - (A'.charpoly.coeff k : tateGaussField C' g ρ')‖ ≤
      Z'.ε0 := by
  obtain ⟨v, B, hB1, hv, hcol, hUt, hchar⟩ := exists_lattice_basis_polyradius Z J hJ D1 hD1 hyp124 hJD hst
  have he' : ∀ l j, J' (Z'.e l j) = σ (J (Z.e l j)) := by
    intro l j
    have e : Z'.e l j = ⟨(Z.e l j : MvPowerSeries (Fin g) C'), hsub (Z.e l j).2⟩ := Subtype.ext (he l j)
    rw [e, hrel]
  have hU' : ∀ j i, J' (Z'.U (Z'.col j) i) = σ (J (Z.U (Z.col j) i)) := by
    intro j i
    have e : Z'.U (Z'.col j) i = ⟨(Z.U (Z.col j) i : MvPowerSeries (Fin g) C'), hsub (Z.U (Z.col j) i).2⟩ :=
      Subtype.ext (hU j i)
    rw [e, hrel]
  have hB' : ∀ j, (Z.e.map J).mulVec (fun i => D1 (v j i)) +
      ∑ l, v j l • (fun i => J (Z.U (Z.col l) i)) = ∑ i, B i j • v i := by
    intro j
    funext l
    apply IsFractionRing.injective (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))
    have := congrFun (hUt j) l
    simp only [sliceExtendedOperator, sliceIdempotentMatrix, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      gaussFieldDerivation_alg, map_add, map_sum, map_mul] at this ⊢
    exact this
  have h2 := oneVarRadiusChange_at2 Z' J' hJ' D1 D2 hD2 hD2le hJD' σ hσ hΔ (Z.e.map J)
    (fun j i => J (Z.U (Z.col j) i)) he' hU' v B hB1 hv hcol hB' hst' k
  rw [Matrix.charpoly_map, Polynomial.coeff_map] at h2
  have h3 : J' ⟨q, hq'⟩ = σ (J ⟨q, hq⟩) := hrel ⟨q, hq⟩
  rw [← gaussFieldToSliceGaussField_norm J' hJ', map_sub, gaussFieldToSliceGaussField_alg, h3]
  refine norm_sub_le_of_ultrametric₂ _ (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (σ (B.charpoly.coeff k))) _ _
    ?_ (by rw [norm_sub_rev]; exact h2)
  rw [← map_sub, norm_algebraMap_tateGaussField_eq_gaussNorm, ← map_sub]
  refine (hσ _).trans ?_
  rw [← hε, ← norm_algebraMap_tateGaussField_eq_gaussNorm, map_sub, ← gaussFieldToSliceGaussField_alg J hJ]
  refine norm_sub_le_of_ultrametric₂ _ (gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' g ρ)) _ _ ?_ (hchar k)
  rw [← map_sub, gaussFieldToSliceGaussField_norm]
  exact hqA

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
