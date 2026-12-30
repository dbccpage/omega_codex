import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {g : Fin d → V}

def restrictedAutomorphism (hK : actionPreservesSubgroup p ρ H V) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) : V →* V where
  toFun v := ⟨ρ σ (v : F), (hK σ hσ v).2 v.2⟩
  map_one' := Subtype.ext (map_one (ρ σ))
  map_mul' v w := Subtype.ext (map_mul (ρ σ) (v : F) w)

theorem restrictedAutomorphism_coe (hK : actionPreservesSubgroup p ρ H V) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (v : V) :
    ((restrictedAutomorphism hK σ hσ v : V) : F) = ρ σ (v : F) := rfl

theorem restrictedAutomorphism_cont (hAct : isJointlyContinuousAction p H0 F ρ) (hK : actionPreservesSubgroup p ρ H V) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ H) : Continuous (restrictedAutomorphism hK σ hσ) := by
  refine Continuous.subtype_mk ?_ _
  exact hAct.comp (continuous_const.prodMk continuous_subtype_val)

theorem restrictedAutomorphism_mul (hK : actionPreservesSubgroup p ρ H V) (σ τ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H)
    (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hστ : ((σ * τ : H0) : padicInertiaSubgroup p) ∈ H) (v : V) :
    restrictedAutomorphism hK (σ * τ) hστ v = restrictedAutomorphism hK σ hσ (restrictedAutomorphism hK τ hτ v) := by
  apply Subtype.ext
  simp only [restrictedAutomorphism_coe, map_mul, MulAut.mul_apply]

variable (hg : IsFreeProPBasis p V d g) (hK : actionPreservesSubgroup p ρ H V)

open Classical in
def abelianizationMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin d) (Fin d) ℤ_[p] :=
  if h : σ ∈ H0 ∧ σ ∈ H then Matrix.of fun i j => padicAbelianization hg (restrictedAutomorphism hK ⟨σ, h.1⟩ h.2 (g i)) j else 1

open Classical in
def foxMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d) :=
  if h : σ ∈ H0 ∧ σ ∈ H then Matrix.of fun i j => padicFoxDerivative hg (restrictedAutomorphism hK ⟨σ, h.1⟩ h.2 (g j)) i else 1

theorem abelianizationMatrix_apply (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (i j : Fin d) :
    abelianizationMatrix hg hK σ i j = padicAbelianization hg (restrictedAutomorphism hK σ hσ (g i)) j := by
  rw [abelianizationMatrix, dif_pos ⟨σ.2, hσ⟩, Matrix.of_apply]

theorem foxMatrix_apply (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (i j : Fin d) :
    foxMatrix hg hK σ i j = padicFoxDerivative hg (restrictedAutomorphism hK σ hσ (g j)) i := by
  rw [foxMatrix, dif_pos ⟨σ.2, hσ⟩, Matrix.of_apply]

theorem padicAbelianization_restrictedAutomorphism (hAct : isJointlyContinuousAction p H0 F ρ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (w : V)
    (j : Fin d) :
    padicAbelianization hg (restrictedAutomorphism hK σ hσ w) j = ∑ i, padicAbelianization hg w i * abelianizationMatrix hg hK σ i j := by
  rw [hom_eq_sum_mul_padicAbelianization hg (fun w => padicAbelianization hg (restrictedAutomorphism hK σ hσ w) j) (fun v w => by
    simp only [map_mul, padicAbelianization_mul, Pi.add_apply])
    (fun k => (padicAbelianization_lc hg k j).comp_continuous (restrictedAutomorphism_cont hAct hK σ hσ)) w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abelianizationMatrix_apply hg hK σ hσ, mul_comm]

theorem abelianizationMatrix_mul (hAct : isJointlyContinuousAction p H0 F ρ) (hHH0 : H ≤ H0) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H)
    (hτ : τ ∈ H) : abelianizationMatrix hg hK (σ * τ) = abelianizationMatrix hg hK τ * abelianizationMatrix hg hK σ := by
  set σ' : H0 := ⟨σ, hHH0 hσ⟩
  set τ' : H0 := ⟨τ, hHH0 hτ⟩
  have hστ : ((σ' * τ' : H0) : padicInertiaSubgroup p) ∈ H := H.mul_mem hσ hτ
  funext i j
  change abelianizationMatrix hg hK ((σ' * τ' : H0) : padicInertiaSubgroup p) i j = _
  rw [abelianizationMatrix_apply hg hK _ hστ, restrictedAutomorphism_mul hK σ' τ' hσ hτ hστ,
    padicAbelianization_restrictedAutomorphism hg hK hAct σ' hσ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [abelianizationMatrix_apply hg hK τ' hτ]

theorem sub_θ (hAct : isJointlyContinuousAction p H0 F ρ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (w : V) :
    galoisSubstRingHom (abelianizationMatrix hg hK) σ (binomialAbelianization hg w) = binomialAbelianization hg (restrictedAutomorphism hK σ hσ w) := by
  rw [binomialAbelianization_apply, binomialAbelianization_apply, map_prod]
  simp only [galoisSubstRingHom_apply, galoisSubst_binomialPower]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [padicAbelianization_restrictedAutomorphism hg hK hAct σ hσ, binomialPower_sum]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
