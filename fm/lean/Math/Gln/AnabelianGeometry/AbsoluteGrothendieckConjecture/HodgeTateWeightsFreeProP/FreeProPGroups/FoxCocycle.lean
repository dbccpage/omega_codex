import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.ActionMatrices

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g) (hK : actionPreservesSubgroup p ρ H V)

theorem foxDerivative_restrictedAutomorphism (hAct : isJointlyContinuousAction p H0 F ρ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (w : V)
    (i : Fin d) :
    padicFoxDerivative hg (restrictedAutomorphism hK σ hσ w) i =
      ∑ l, foxMatrix hg hK σ i l * galoisSubst p (abelianizationMatrix hg hK) σ (padicFoxDerivative hg w l) := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  set sH := galoisSubstRingHom (abelianizationMatrix hg hK) (σ : padicInertiaSubgroup p) with hsH
  have hsub : padicSeriesMaximalIdeal p d ^ k ≤ (padicSeriesMaximalIdeal p d ^ k).comap sH := fun f hf => by
    rw [Ideal.mem_comap, hsH, galoisSubstRingHom_apply]; exact galoisSubst_mem_maximalIdeal_pow p _ _ k hf
  set q := Ideal.quotientMap (padicSeriesMaximalIdeal p d ^ k) sH hsub with hqdef
  have hq : ∀ f, q (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (galoisSubst p (abelianizationMatrix hg hK) σ f) := fun f => by
    rw [hqdef, Ideal.quotientMap_mk, hsH, galoisSubstRingHom_apply]
  set G : (Fin d → truncatedSeriesRing p d k) → Fin d → truncatedSeriesRing p d k := fun c i =>
    ∑ l, Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (foxMatrix hg hK σ i l) * q (c l) with hG
  have hL : ∀ w i, G (truncatedFoxDerivative hg k w) i = Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k)
      (∑ l, foxMatrix hg hK σ i l * galoisSubst p (abelianizationMatrix hg hK) σ (padicFoxDerivative hg w l)) := by
    intro w i
    simp only [hG, map_sum, map_mul, ← padicFoxDerivative_spec, hq]
  let Ψ2 : V →* truncatedSemidirectProduct p d k :=
    { toFun := fun w => ⟨Multiplicative.ofAdd (G (truncatedFoxDerivative hg k w)),
        Multiplicative.ofAdd (abelianizationModPow hg k (restrictedAutomorphism hK σ hσ w))⟩
      map_one' := by
        refine SemidirectProduct.ext (truncatedModuleGroup_ext fun i => ?_) (exponentGroupModPow_ext fun i => ?_)
        · show G (truncatedFoxDerivative hg k 1) i = 0
          rw [hL, padicFoxDerivative_one]
          simp only [Pi.zero_apply, ← galoisSubstRingHom_apply, map_zero, mul_zero, Finset.sum_const_zero]
        · show abelianizationModPow hg k (restrictedAutomorphism hK σ hσ 1) i = 0
          rw [map_one, abelianizationModPow_one]; rfl
      map_mul' := fun v w => by
        refine SemidirectProduct.ext (truncatedModuleGroup_ext fun i => ?_) (exponentGroupModPow_ext fun i => ?_)
        · show G (truncatedFoxDerivative hg k (v * w)) i = G (truncatedFoxDerivative hg k v) i +
            truncatedBinomialMonomial p d k (abelianizationModPow hg k (restrictedAutomorphism hK σ hσ v)) * G (truncatedFoxDerivative hg k w) i
          rw [hL, hL, hL, ← binomialAbelianization_mk, ← sub_θ hg hK hAct σ hσ v, ← map_mul, ← map_add]
          congr 1
          simp only [← galoisSubstRingHom_apply, padicFoxDerivative_crossed, map_add, map_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
        · show abelianizationModPow hg k (restrictedAutomorphism hK σ hσ (v * w)) i =
            abelianizationModPow hg k (restrictedAutomorphism hK σ hσ v) i + abelianizationModPow hg k (restrictedAutomorphism hK σ hσ w) i
          rw [map_mul, abelianizationModPow_mul]; rfl }
  have hlc2 : IsLocallyConstant Ψ2 :=
    (((truncatedFoxDerivative_lc hg k).comp G).prodMk ((abelianizationModPow_lc hg k).comp_continuous
      (restrictedAutomorphism_cont hAct hK σ hσ))).comp fun pr =>
        (⟨Multiplicative.ofAdd pr.1, Multiplicative.ofAdd pr.2⟩ : truncatedSemidirectProduct p d k)
  have hlc1 : IsLocallyConstant ((freeBasisToSemidirect hg k).comp (restrictedAutomorphism hK σ hσ)) := by
    rw [MonoidHom.coe_comp]
    exact (freeBasisToSemidirect_lc hg k).comp_continuous (restrictedAutomorphism_cont hAct hK σ hσ)
  have e : (freeBasisToSemidirect hg k).comp (restrictedAutomorphism hK σ hσ) = Ψ2 := by
    refine locallyConstant_hom_ext_of_isPGroup hg (truncatedSemidirectProduct_pgroup k) hlc1 hlc2 fun j => ?_
    refine SemidirectProduct.ext (truncatedModuleGroup_ext fun i => ?_) (exponentGroupModPow_ext fun i => rfl)
    show truncatedFoxDerivative hg k (restrictedAutomorphism hK σ hσ (g j)) i = G (truncatedFoxDerivative hg k (g j)) i
    rw [hL, ← padicFoxDerivative_spec, padicFoxDerivative_gen, ← foxMatrix_apply hg hK σ hσ]
    congr 1
    simp [← galoisSubstRingHom_apply, Pi.single_apply, apply_ite]
  have := congrArg (fun x : truncatedSemidirectProduct p d k =>
    Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) x.left i) (DFunLike.congr_fun e w)
  change truncatedFoxDerivative hg k (restrictedAutomorphism hK σ hσ w) i = G (truncatedFoxDerivative hg k w) i at this
  rw [padicFoxDerivative_spec, this, hL]

theorem foxMatrix_mul (hAct : isJointlyContinuousAction p H0 F ρ) (hHH0 : H ≤ H0) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H)
    (hτ : τ ∈ H) :
    foxMatrix hg hK (σ * τ) =
      foxMatrix hg hK σ * (foxMatrix hg hK τ).map (galoisSubst p (abelianizationMatrix hg hK) σ) := by
  set σ' : H0 := ⟨σ, hHH0 hσ⟩
  set τ' : H0 := ⟨τ, hHH0 hτ⟩
  have hστ : ((σ' * τ' : H0) : padicInertiaSubgroup p) ∈ H := H.mul_mem hσ hτ
  refine Matrix.ext fun i j => ?_
  change foxMatrix hg hK ((σ' * τ' : H0) : padicInertiaSubgroup p) i j = _
  rw [foxMatrix_apply hg hK _ hστ, restrictedAutomorphism_mul hK σ' τ' hσ hτ hστ,
    foxDerivative_restrictedAutomorphism hg hK hAct σ' hσ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, foxMatrix_apply hg hK τ' hτ]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
