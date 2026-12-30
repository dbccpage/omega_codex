import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.TestFunctionUnitAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X ArtinAllFieldsLemmas.KatzTestFunctionInvariance

namespace ArtinAllFieldsLemmas.KatzTestFunctionInvariance

theorem weight {K : Type} [Field K] [NumberField K] (R : Finset (K →+* ℂ)) (γ : Kˣ) (k : (K →+* ℂ) → ℤ)
    (hk : ∀ σ, (σ ∈ R → 1 ≤ k σ) ∧ (σ ∉ R → k σ ≤ 0)) :
    (∏ σ ∈ R, (σ (γ : K))⁻¹) * (∏ σ : K →+* ℂ, σ (γ : K) ^ k σ) *
      ∏ σ : K →+* ℂ, (if σ ∈ R then (σ (γ : K))⁻¹ ^ (k σ - 1).toNat else σ (γ : K) ^ (-k σ).toNat) = 1 := by
  rw [show (∏ σ ∈ R, (σ (γ : K))⁻¹) = ∏ σ : K →+* ℂ, if σ ∈ R then (σ (γ : K))⁻¹ else 1 by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun σ _ => ?_
  have ne : σ (γ : K) ≠ 0 := (map_ne_zero σ).2 γ.ne_zero
  split_ifs with h
  · have := (hk σ).1 h
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow', ← zpow_neg_one, ← zpow_add₀ ne, ← zpow_add₀ ne]
    rw [show -1 + k σ + -(k σ - 1) = 0 by ring, zpow_zero]
  · have := (hk σ).2 h
    rw [one_mul, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ne, add_neg_cancel, zpow_zero]

end ArtinAllFieldsLemmas.KatzTestFunctionInvariance

theorem ArtinAllFieldsProofs.Z.X.headTestInv_holds : ArtinAllFieldsProofs.Z.X.HeadTestInv := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTestInv
  intro p _ ι E _ _ ιE hstd K _ _ _ S hS U hU a ha χ k hχ hc
  refine ⟨fun y hy w hw => valuation_eq_one_of_testFunction_ne_zero hU ha _ hy (hw.elim (fun h => hS.P_sub h) fun h => hS.ConjugatePlaces_subset h), fun γ hγ => ?_⟩
  funext l u
  have det : Matrix.GeneralLinearGroup.det (ArtinGalois.Z.iK K 1 (gl1 γ)) = Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom γ := by
    refine Units.ext ((glOne_det_val_eq_entry _).trans ?_)
    simp [gl1, ArtinGalois.Z.iK]
  have hft := fourier_scale hstd hS hU ha hχ hc hS.P_sub hγ (c := ∏ σ : K →+* ℂ, σ (γ : K) ^ k σ) (by
    rw [det, ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.sm_principal_eq_prod_embedding, ← map_inv₀, ← Finset.prod_inv_distrib]
    simp only [zpow_neg, inv_inv]) (ArtinGalois.Z.iK K 1 l).val
  rw [← Units.val_mul, ← map_mul] at hft
  have ev1 : ∀ σ (M : ArtinSoluble.X.Katz.SquareMatrix₂ 1 ℂ), ArtinSoluble.X.Katz.ev (.id ℂ) M (katzMonomialSymbol E ιE K k σ) = M 0 0 ^ degOf E ιE K k σ :=
    fun σ M => by simp [ArtinSoluble.X.Katz.ev, katzMonomialSymbol]
  have gv : (gl1 γ).val 0 0 = (γ : K) := by simp [gl1]
  have gi : (gl1 γ)⁻¹.val 0 0 = (γ : K)⁻¹ := by
    rw [← map_inv]; simp [gl1]
  have hQ : ∀ σ : K →+* ℂ,
      ((if h : σ ∈ Φ E ιE K then (gl1 γ)⁻¹.val.map σ * u ⟨σ, h⟩ * (1 : GL (Fin 1) K).val.map σ
          else (l * gl1 γ).val.map σ) 0 0) ^ degOf E ιE K k σ =
        (if σ ∈ Φ E ιE K then (σ (γ : K))⁻¹ ^ (k σ - 1).toNat
          else σ (γ : K) ^ (-k σ).toNat) * ((if h : σ ∈ Φ E ιE K then u ⟨σ, h⟩ else l.val.map σ) 0 0) ^ degOf E ιE K k σ := by
    intro σ
    by_cases h : σ ∈ Φ E ιE K <;> simp [degOf, h, Matrix.mul_apply, gv, gi, mul_pow, mul_comm]
  simp only [ArtinSoluble.X.Katz.move, ArtinSoluble.X.Katz.polynomialWeightFraction, ev1, inv_one, one_mul, pow_one, hft]
  rw [Finset.prod_congr rfl fun σ _ => hQ σ, Finset.prod_mul_distrib, show (∏ σ ∈ Φ E ιE K, σ ((gl1 γ)⁻¹.val.det)) = ∏ σ ∈ Φ E ιE K, (σ (γ : K))⁻¹ from
      Finset.prod_congr rfl fun σ _ => by rw [Matrix.det_fin_one, gi, map_inv₀]]
  have w := weight (Φ E ιE K) γ k hc.2
  linear_combination (ArtinSoluble.X.Katz.ft (P ι E ιE K) (hA ι S (P ι E ιE K) U a χ k) (ArtinGalois.Z.iK K 1 l).val *
    ∏ σ : K →+* ℂ, ((if h : σ ∈ Φ E ιE K then u ⟨σ, h⟩ else l.val.map σ) 0 0) ^ degOf E ιE K k σ) * w
