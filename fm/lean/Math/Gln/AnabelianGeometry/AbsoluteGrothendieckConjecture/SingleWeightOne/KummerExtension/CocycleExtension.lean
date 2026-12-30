import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.TwistedCoboundary

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

def cocycleExtMatrix (c : padicInertiaSubgroup p → ℤ_[p]) (σ : padicInertiaSubgroup p) : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  !![((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]), ((c σ : ℤ_[p]) : ℚ_[p]); 0, 1]

variable {c : padicInertiaSubgroup p → ℤ_[p]}

theorem cocycleExtMatrix_one (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) : cocycleExtMatrix c 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cocycleExtMatrix, inertiaCyclotomicCharVal_one, kummerCocycleOfP_one hc]

theorem cocycleExtMatrix_mul (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (σ τ : padicInertiaSubgroup p) :
    cocycleExtMatrix c (σ * τ) = cocycleExtMatrix c σ * cocycleExtMatrix c τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cocycleExtMatrix, Matrix.mul_apply, Fin.sum_univ_two, hc, inertiaCyclotomicCharVal_mul]
  ring

def cocycleExtMatrixHom (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) :
    padicInertiaSubgroup p →* Matrix (Fin 2) (Fin 2) ℚ_[p] where
  toFun := cocycleExtMatrix c
  map_one' := cocycleExtMatrix_one hc
  map_mul' := cocycleExtMatrix_mul hc

def cocycleExtAction (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) :
    padicInertiaSubgroup p →* (padicRationalSpace p (1 + 1) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + 1)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ_[p] (Fin 2 → ℚ_[p])).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (cocycleExtMatrixHom hc).toHomUnits)

theorem cocycleExtAction_apply (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (σ : padicInertiaSubgroup p)
    (a : padicRationalSpace p (1 + 1)) : cocycleExtAction hc σ a = (cocycleExtMatrix c σ).mulVec a := by
  simp [cocycleExtAction, cocycleExtMatrixHom, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Matrix.GeneralLinearGroup.coe_toLin]

theorem cocycleExtAction_zero (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (σ : padicInertiaSubgroup p)
    (a : padicRationalSpace p (1 + 1)) :
    cocycleExtAction hc σ a 0 = ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * a 0 + ((c σ : ℤ_[p]) : ℚ_[p]) * a 1 := by
  rw [cocycleExtAction_apply]
  simp [cocycleExtMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem cocycleExtAction_one (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (σ : padicInertiaSubgroup p)
    (a : padicRationalSpace p (1 + 1)) : cocycleExtAction hc σ a 1 = a 1 := by
  rw [cocycleExtAction_apply]
  simp [cocycleExtMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def cocycleExtLinearForm (δ : ℂ_[p]) : padicRationalSpace p (1 + 1) →+ ℂ_[p] where
  toFun a := algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1)
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, map_add]; ring

def cocycleExtSecondCoord : Fin 1 → (padicRationalSpace p (1 + 1) →+ ℂ_[p]) := fun _ =>
  { toFun := fun a => algebraMap ℚ_[p] ℂ_[p] (a 1)
    map_zero' := by simp
    map_add' := fun a b => by simp }

theorem continuous_algebraMap_padic_padicComplex₂ : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
  AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1
    (fun x => by rw [padicComplex_norm_algebraMap, one_mul])

theorem cocycle_continuous_of_tendsto_zero (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ)
    (hs : Tendsto c (𝓝 1) (𝓝 0)) : Continuous c := by
  rw [continuous_iff_continuousAt]
  intro σ₀
  have ht : Tendsto (fun σ : padicInertiaSubgroup p => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
    have := (continuous_const_mul σ₀⁻¹).tendsto σ₀
    rwa [inv_mul_cancel] at this
  have h2 := ((hs.comp ht).const_mul (inertiaCyclotomicCharVal p σ₀)).const_add (c σ₀)
  rw [mul_zero, add_zero] at h2
  refine h2.congr (fun σ => ?_)
  simp only [Function.comp_apply]
  rw [← hc, mul_inv_cancel_left]

theorem hodgeTate_cocycleExtAction (hc : ∀ σ τ, c (σ * τ) = c σ + inertiaCyclotomicCharVal p σ * c τ) (hcc : Continuous c)
    (δ : ℂ_[p]) (hδ : ∀ σ, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ - δ = (rankOneBaseCp p).ι (c σ))
    (σ₀ : padicInertiaSubgroup p) (hσ₀ : inertiaCyclotomicCharVal p σ₀ = 1) (hcσ₀ : c σ₀ ≠ 0) :
    isHodgeTateLatticeAction p 1 (cocycleExtAction hc) (cocycleExtLinearForm δ) cocycleExtSecondCoord := by
  have halg := continuous_algebraMap_padic_padicComplex₂ (p := p)
  have hχq : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) :=
    continuous_subtype_val.comp (inertiaCyclotomicChar_cont (p := p))
  have hcq : Continuous fun σ : padicInertiaSubgroup p => ((c σ : ℤ_[p]) : ℚ_[p]) :=
    continuous_subtype_val.comp hcc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ a ha i
    fin_cases i
    · show ‖cocycleExtAction hc σ a 0‖ ≤ 1
      rw [cocycleExtAction_zero]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha 0)
      · rw [norm_mul]
        exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha 1)
    · show ‖cocycleExtAction hc σ a 1‖ ≤ 1
      rw [cocycleExtAction_one]
      exact ha 1
  · intro a
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun σ => cocycleExtAction hc σ a 0
      simp only [cocycleExtAction_zero]
      exact (hχq.mul continuous_const).add (hcq.mul continuous_const)
    · show Continuous fun σ => cocycleExtAction hc σ a 1
      simp only [cocycleExtAction_one]
      exact continuous_const
  · show Continuous fun a : padicRationalSpace p (1 + 1) =>
      algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1)
    exact (halg.comp (continuous_apply 0)).add (continuous_const.mul (halg.comp (continuous_apply 1)))
  · intro l
    exact halg.comp (continuous_apply 1)
  · intro a ha
    have ha' : algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1) = 0 := ha
    by_cases h1 : a 1 = 0
    · rw [h1, map_zero, mul_zero, add_zero] at ha'
      have h0 : a 0 = 0 := (map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).1 ha'
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · exfalso
      have hne : algebraMap ℚ_[p] ℂ_[p] (a 1) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).2 h1
      have hδq : δ = algebraMap ℚ_[p] ℂ_[p] (-(a 0) / a 1) := by
        rw [map_div₀, map_neg, eq_div_iff hne]
        linear_combination ha'
      have e := hδ σ₀
      rw [hσ₀, map_one, one_mul, hδq, padicInertia_smul_algebraMap, sub_self] at e
      apply hcσ₀
      have e' : algebraMap ℚ_[p] ℂ_[p] ((c σ₀ : ℤ_[p]) : ℚ_[p]) = 0 := e.symm
      have e'' : ((c σ₀ : ℤ_[p]) : ℚ_[p]) = 0 :=
        (map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).1 e'
      exact PadicInt.coe_eq_zero.mp e''
  · intro σ a
    show algebraMap ℚ_[p] ℂ_[p] (cocycleExtAction hc σ a 0) +
        δ * algebraMap ℚ_[p] ℂ_[p] (cocycleExtAction hc σ a 1) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) *
        σ • (algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1))
    rw [cocycleExtAction_zero, cocycleExtAction_one, padicInertiaSubgroup_smul_add, padicInertiaSubgroup_smul_mul, padicInertia_smul_algebraMap,
      padicInertia_smul_algebraMap]
    have e : algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * σ • δ - δ =
        algebraMap ℚ_[p] ℂ_[p] ((c σ : ℤ_[p]) : ℚ_[p]) := hδ σ
    show _ = algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * _
    rw [map_add, map_mul, map_mul]
    linear_combination (-(algebraMap ℚ_[p] ℂ_[p] (a 1))) * e
  · intro σ l a
    show algebraMap ℚ_[p] ℂ_[p] (cocycleExtAction hc σ a 1) = σ • algebraMap ℚ_[p] ℂ_[p] (a 1)
    rw [cocycleExtAction_one, padicInertia_smul_algebraMap]
  · intro lc lu h
    have h1 := h (![1, 0] : Fin 2 → ℚ_[p])
    have h2 := h (![0, 1] : Fin 2 → ℚ_[p])
    simp [cocycleExtLinearForm, cocycleExtSecondCoord] at h1 h2
    have hl : lu 0 = 0 := by
      rw [h1, zero_mul, zero_add] at h2
      exact h2
    refine ⟨h1, ?_⟩
    funext l
    fin_cases l
    exact hl

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
