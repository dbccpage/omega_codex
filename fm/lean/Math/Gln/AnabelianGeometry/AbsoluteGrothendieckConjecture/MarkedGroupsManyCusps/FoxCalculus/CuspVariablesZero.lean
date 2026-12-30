import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.CuspEvaluationHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.PadicPowerDerivative
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))

def fθk : (⊤ : Subgroup V) →* padicIntMvPowerSeries p (g * 2 + m) := (cuspVariablesZeroHom p g m).toMonoidHom.comp (binomialAbelianization hg)

def foxDerivativeCuspZero (v : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) : padicIntMvPowerSeries p (g * 2 + m) :=
  k0 p g m (padicFoxDerivative hg v i)

theorem fθk_apply (v : (⊤ : Subgroup V)) : fθk p hg v = k0 p g m (binomialAbelianization hg v) :=
  cuspVariablesZeroHom_apply p _

theorem fθk_eq (v : (⊤ : Subgroup V)) : fθk p hg v = fQ p g m (fun j => padicAbelianization hg v (ab m j)) := by
  rw [fθk_apply, ← cuspVariablesZeroHom_apply, binomialAbelianization_apply, map_prod, Fin.prod_univ_add]
  simp only [cuspVariablesZeroHom_apply]
  have h2 : ∀ c : Fin m, k0 p g m (onePlusXPadicPow p (Fin.natAdd (g * 2) c) (padicAbelianization hg v (Fin.natAdd (g * 2) c))) = 1 :=
    fun c => cuspVariablesZero_pow_cusp p c _
  have h1 : ∀ j : Fin (g * 2), k0 p g m (onePlusXPadicPow p (Fin.castAdd m j) (padicAbelianization hg v (Fin.castAdd m j))) =
      onePlusXPadicPow p (ab m j) (padicAbelianization hg v (ab m j)) := fun j => cuspVariablesZero_pow_handle p j _
  simp only [h1, h2, Finset.prod_const_one, mul_one]
  rfl

theorem fDk_crossed (v w : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg (v * w) i = foxDerivativeCuspZero p hg v i + fθk p hg v * foxDerivativeCuspZero p hg w i := by
  simp only [foxDerivativeCuspZero, fθk_apply, ← cuspVariablesZeroHom_apply, padicFoxDerivative_crossed, map_add, map_mul]

theorem isLocallyConstant_mk_cuspVariablesZero {X : Type} [TopologicalSpace X] (G : X → padicIntMvPowerSeries p (g * 2 + m))
    (hG : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p (g * 2 + m) ^ k) (G v)) (k : ℕ) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p (g * 2 + m) ^ k) (k0 p g m (G v)) :=
  isLocallyConstant_of_factors_through (hG k) fun v w hvw => by
    rw [Ideal.Quotient.eq] at hvw ⊢
    rw [← cuspVariablesZeroHom_apply, ← cuspVariablesZeroHom_apply, ← map_sub, cuspVariablesZeroHom_apply]
    exact k0_mem p k hvw

theorem fDk_lc (k : ℕ) (i : Fin (g * 2 + m)) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p (g * 2 + m) ^ k) (foxDerivativeCuspZero p hg v i) :=
  isLocallyConstant_mk_cuspVariablesZero p (fun v => padicFoxDerivative hg v i) (fun k => padicFoxDerivative_lc hg k i) k

theorem fθk_lc (k : ℕ) :
    IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p (g * 2 + m) ^ k) (fθk p hg v) := by
  simp only [fθk_apply]
  exact isLocallyConstant_mk_cuspVariablesZero p (fun v => binomialAbelianization hg v) (fun k => binomialAbelianization_lc hg k) k

theorem k0_one : k0 p g m 1 = 1 := by rw [← cuspVariablesZeroHom_apply, map_one]
theorem k0_zero : k0 p g m 0 = 0 := by rw [← cuspVariablesZeroHom_apply, map_zero]

theorem fDk_gen (j i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg (bs α β x j) i = (Pi.single j (1 : padicIntMvPowerSeries p (g * 2 + m)) : Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m)) i := by
  rw [foxDerivativeCuspZero, padicFoxDerivative_gen]
  simp only [Pi.single_apply]
  split_ifs
  · exact k0_one p
  · exact k0_zero p

theorem foxCharacter_cusp_eq_one (c : Fin m) : fθk p hg (bs α β x (cu g c)) = 1 := by
  rw [fθk_eq, padicAbelianization_gen]
  have : (fun j => (Pi.single (cu g c) (1 : ℤ_[p]) : Fin (g * 2 + m) → ℤ_[p]) (ab m j)) = 0 := by
    funext j
    rw [Pi.single_apply, if_neg (handle_index_ne_cusp_index j c), Pi.zero_apply]
  rw [this, fQ_zero_eq_one]

theorem fθk_inv (v : (⊤ : Subgroup V)) : fθk p hg v * fθk p hg v⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem fDk_one (i : Fin (g * 2 + m)) : foxDerivativeCuspZero p hg 1 i = 0 := by
  rw [foxDerivativeCuspZero, padicFoxDerivative_one, Pi.zero_apply, k0_zero]

theorem fDk_inv (v : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg v⁻¹ i = -(fθk p hg v⁻¹ * foxDerivativeCuspZero p hg v i) := by
  have h := fDk_crossed p hg v⁻¹ v i
  rw [inv_mul_cancel, fDk_one] at h
  linear_combination -h

theorem fDk_conj (t y : (⊤ : Subgroup V)) (hy : fθk p hg y = 1) (i : Fin (g * 2 + m)) :
    foxDerivativeCuspZero p hg (t * y * t⁻¹) i = fθk p hg t * foxDerivativeCuspZero p hg y i := by
  have ht := fθk_inv p hg t
  rw [fDk_crossed, fDk_crossed, fDk_inv]
  simp only [map_mul, hy]
  linear_combination (-(foxDerivativeCuspZero p hg t i)) * ht

theorem coeff_zero_foxDeriv (v : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) :
    coeff 0 (padicFoxDerivative hg v i) = padicAbelianization hg v i := by
  rw [hom_eq_sum_mul_padicAbelianization hg (fun v => coeff 0 (padicFoxDerivative hg v i)) (fun v w => by
      simp only [padicFoxDerivative_crossed, map_add, coeff_zero_mul_padicInt_series, coeff_zero_theta hg, one_mul])
    (fun k => coeff_lc (fun v => padicFoxDerivative hg v i) (fun k => padicFoxDerivative_lc hg k i) 0 k) v]
  simp only [padicFoxDerivative_gen, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), map_zero, zero_mul]
  · simp

theorem coeff_zero_reducedFoxDeriv (v : (⊤ : Subgroup V)) (i : Fin (g * 2 + m)) :
    coeff 0 (foxDerivativeCuspZero p hg v i) = padicAbelianization hg v i := by
  rw [foxDerivativeCuspZero, k0_coeff, if_pos (fun c => by simp), coeff_zero_foxDeriv]

theorem cusp_padicPow_conj_action (hMk : Marked p ρ x) (c : Fin m) :
    ∃ e' : Multiplicative ℤ_[p] →* (⊤ : Subgroup V), Continuous e' ∧
      e' (Multiplicative.ofAdd 1) = bs α β x (cu g c) ∧ ∀ σ : H0, ∃ t : (⊤ : Subgroup V),
        restrictedAutomorphism hK σ σ.2 (bs α β x (cu g c)) =
          t * e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹ := by
  obtain ⟨e, he, he1, heσ⟩ := hMk c.castSucc
  have hb : bs α β x (cu g c) = ⟨x c.castSucc, Subgroup.mem_top _⟩ := by
    simp [bs, cu]
  refine ⟨e.codRestrict (⊤ : Subgroup V) fun _ => Subgroup.mem_top _, he.subtype_mk _,
    by rw [hb]; exact Subtype.ext he1, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := heσ σ
  refine ⟨⟨t, Subgroup.mem_top _⟩, Subtype.ext ?_⟩
  rw [restrictedAutomorphism_coe, hb]
  simpa using ht

theorem padicAbelianization_cusp_pow (e' : Multiplicative ℤ_[p] →* (⊤ : Subgroup V)) (he' : Continuous e') (c : Fin m)
    (he1 : e' (Multiplicative.ofAdd 1) = bs α β x (cu g c)) (s : ℤ_[p]) (j : Fin (g * 2 + m)) :
    padicAbelianization hg (e' (Multiplicative.ofAdd s)) j = s * (if j = cu g c then 1 else 0) := by
  have hθ : fθk p hg (e' (Multiplicative.ofAdd 1)) = 1 := by rw [he1, foxCharacter_cusp_eq_one]
  rw [← coeff_zero_reducedFoxDeriv, derivation_padicPow_eq_smul p (fun v => foxDerivativeCuspZero p hg v j) (fθk p hg) (fun v w => fDk_crossed p hg v w j)
    (fun k => fDk_lc p hg k j) e' he' hθ s, he1, fDk_gen, coeff_smul, Pi.single_apply]
  split_ifs <;> simp

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
