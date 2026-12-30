import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.WeightFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.GroupLikeElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FoxMatrixSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.W71.Du MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V N : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

def groupLikeCharacter (hP : Pair p ρ V act ab) : V →* (padicIntMvPowerSeries p h)ˣ where
  toFun v := groupElementUnit (ab (v : F))
  map_one' := by
    ext1
    show th p (ab 1) = 1
    rw [abelianCoords_one hP.2.2.1, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1]
  map_mul' v w := by
    ext1
    show th p (ab ((v : F) * w)) = th p (ab v) * th p (ab w)
    rw [abelianCoords_mul hP.2.2.1 v.2 w.2, binomialMonomial_add (p := p)]

theorem groupLikeCharacter_val (hP : Pair p ρ V act ab) (v : V) : (groupLikeCharacter hP v : padicIntMvPowerSeries p h) = th p (ab v) := rfl
theorem inv_character_val_eq_th_neg (hP : Pair p ρ V act ab) (v : V) : ((groupLikeCharacter hP)⁻¹ v : padicIntMvPowerSeries p h) = th p (-ab v) := rfl

theorem continuous_groupLikeCharacter (hP : Pair p ρ V act ab) : Continuous fun v : V => (groupLikeCharacter hP v : padicIntMvPowerSeries p h) :=
  continuous_of_isLocallyConstant_mk_pow fun k => isLocallyConstant_mk_binomialMonomial hP.2.2.1 k

theorem continuous_inv_character_val (hP : Pair p ρ V act ab) : Continuous fun v : V => ((groupLikeCharacter hP)⁻¹ v : padicIntMvPowerSeries p h) := by
  have := continuous_integralInversion.comp (continuous_groupLikeCharacter hP)
  convert this using 1
  funext v
  rw [Function.comp_apply, groupLikeCharacter_val, integralInversion_th, inv_character_val_eq_th_neg]

theorem groupLikeCharacter_galois (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (v w : V)
    (hw : (w : F) = ρ σ v) : (groupLikeCharacter hP w : padicIntMvPowerSeries p h) = openActionSubst p act σ (groupLikeCharacter hP v) := by
  rw [groupLikeCharacter_val, groupLikeCharacter_val, hw, binomialMonomial_action_eq_openActionSubst hP σ hσ v.2]

theorem inv_character_val_equivariant (hP : Pair p ρ V act ab) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (v w : V)
    (hw : (w : F) = ρ σ v) : ((groupLikeCharacter hP)⁻¹ w : padicIntMvPowerSeries p h) = openActionSubst p act σ ((groupLikeCharacter hP)⁻¹ v) := by
  rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ← map_inv, ← map_inv]
  exact groupLikeCharacter_galois hP σ hσ _ _ (by rw [Subgroup.coe_inv, Subgroup.coe_inv, map_inv, hw])

theorem continuous_galois_subst (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : Continuous (openActionSubst p act σ) := by
  refine continuous_of_isLocallyConstant_mk_pow fun k => ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(isLocallyConstant_mk_maximalIdeal_pow continuous_id k).eventually_eq x] with y hy
  have := openActionSubst_mem_pow act σ k (Ideal.Quotient.eq.1 hy)
  rw [← subL_apply, map_sub, subL_apply, subL_apply] at this
  exact Ideal.Quotient.eq.2 this

theorem lowOrderFunctionals_le_span_weight (hP : Pair p ρ V act ab) {j : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : H ≤ act.G) (f0 : F → padicIntMvPowerSeries p h)
    (hf0 : ∀ v : V, f0 v = (groupLikeCharacter hP)⁻¹ v - 1) (hS : ∀ J : Fin h →₀ ℕ, multiIndexTotalDegree J < j →
      (fun y => GaussFieldAbelConverse.zc p (coeff J (f0 y))) ∈ WeightFunctionSpan p (actionExtendById ρ) H Set.univ) :
    lowOrderFunctionals p h j ≤ Submodule.span ℂ_[p] {f | f ∈ lowOrderFunctionals p h j ∧ ∃ k : ℤ, WtA p (openActionSubst p act) H k f} := by
  have hex : ∀ (σ : padicInertiaSubgroup p) (v : V), ∃ w : V, σ ∈ H → (w : F) = actionExtendById ρ σ v := by
    intro σ v
    by_cases hσ : σ ∈ H
    · exact ⟨⟨ρ ⟨σ, hP.1 (hH hσ)⟩ v, (hP.2.1 _ (hH hσ) _).2 v.2⟩, fun _ => (actionExtendById_of_mem ρ _ _).symm⟩
    · exact ⟨v, fun hh => absurd hh hσ⟩
  choose aV haV using hex
  refine le_span_weight_functions_of_descent aV (openActionSubst p act) H (fun v => ((groupLikeCharacter hP)⁻¹ v : padicIntMvPowerSeries p h)) (fun σ hσ v => ?_) _
    (finiteDimensional_coeffFunctions _ _) (fun σ _ => lowOrderFunctionals_galois_stable act σ σ⁻¹) (fun f hf h0 => lowOrderFunctionals_eq_zero_of_groupLike hf fun a => ?_) ?_
  · exact inv_character_val_equivariant hP ⟨σ, hP.1 (hH hσ)⟩ (hH hσ) _ _ ((haV σ v hσ).trans (actionExtendById_of_mem ρ _ _))
  · obtain ⟨v, hv, hva⟩ := hP.2.2.2.1 (-a)
    have := h0 ⟨v, hv⟩
    rwa [inv_character_val_eq_th_neg, hva, neg_neg] at this
  · refine comp_mem_of_mem_coeffFunctions _ _ _ fun _ I hI => ?_
    have := Submodule.add_mem _ (comp_mem_WS_of_equivariant aV (actionExtendById ρ) H Subtype.val (fun σ hσ v => haV σ v hσ) (hS I hI))
      (const_mem_WS aV H (GaussFieldAbelConverse.zc p (coeff I (1 : padicIntMvPowerSeries p h))))
    convert this using 1
    funext v
    rw [Pi.add_apply, hf0, ← map_add, ← map_add, sub_add_cancel]

theorem crossedMap_coeff_eval_mem_WS {ω : V →* (padicIntMvPowerSeries p h)ˣ} {j : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    (hE : lowOrderFunctionals p h j ≤ Submodule.span ℂ_[p] {f | f ∈ lowOrderFunctionals p h j ∧ ∃ k : ℤ, WtA p (openActionSubst p act) H k f})
    (hS : ∀ f, isCrossedMap V N ω f → ∀ J : Fin h →₀ ℕ, multiIndexTotalDegree J < j →
      (fun y => GaussFieldAbelConverse.zc p (coeff J (f y))) ∈ WeightFunctionSpan p (actionExtendById ρ) H Set.univ)
    {κ : Type} [Fintype κ] (g : F → κ → padicIntMvPowerSeries p h)
    (hg : ∀ f, isCrossedMap V N ω f → ∃ c : κ → padicIntMvPowerSeries p h, ∀ y, f y = ∑ i, c i * g y i)
    (b : padicInertiaSubgroup p → {f // isCrossedMap V N ω f} → {f // isCrossedMap V N ω f})
    (hb : ∀ σ ∈ H, ∀ f y, (b σ f).1 (actionExtendById ρ σ y) = inertiaCyclotomicCharVal p σ • openActionSubst p act σ (f.1 y)) (y0 : F)
    (J : Fin h →₀ ℕ) (hJ : multiIndexTotalDegree J < j) :
    (fun f : {f // isCrossedMap V N ω f} => GaussFieldAbelConverse.zc p (coeff J (f.1 y0))) ∈ WeightFunctionSpan p b H Set.univ := by
  have h1 : Submodule.span ℂ_[p] {f | f ∈ lowOrderFunctionals p h j ∧ ∃ k : ℤ, WtA p (openActionSubst p act) H k f} ≤
      (WeightFunctionSpan p b H Set.univ).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun f => f.1 y0) := by
    refine Submodule.span_le.2 ?_
    rintro l ⟨hl, k, hk⟩
    have := finiteDimensional_coeffFunctions j g
    refine eval_mem_WS (actionExtendById ρ) b H (coeffFunctionSpan j g ⊓ WeightFunctionSpan p (actionExtendById ρ) H Set.univ)
      (Submodule.finiteDimensional_of_le inf_le_left) inf_le_right (fun f y => l (f.1 y))
      (fun f => comp_mem_of_mem_coeffFunctions (fun (g : padicIntMvPowerSeries p h) (_ : Unit) => g) f.1 (coeffFunctionSpan j g ⊓ WeightFunctionSpan p (actionExtendById ρ) H Set.univ)
        (fun _ I hI => Submodule.mem_inf.2 ⟨?_, hS f.1 f.2 I hI⟩) l hl) (1 + k) (fun σ hσ f y => ?_) y0
    · obtain ⟨c, hc⟩ := hg f.1 f.2
      simp only [hc]
      exact coeff_linear_comb_mem_coeffFunctions g c I hI
    · rw [hb σ hσ, (lowOrderFunctionals_linear hl).2.1, hk σ hσ, zc_chi_eq_cyclotomicCharPow_one, ← mul_assoc, chiPow_add]
  exact h1 (hE (Submodule.subset_span ⟨(), J, hJ, rfl⟩))

theorem isCrossedMap_galois_twist [IsTopologicalGroup F] (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ V act ab)
    (hN : ∀ σ : H0, ∀ r ∈ N, ρ σ r ∈ N) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (a : ℤ_[p]) {f : F → padicIntMvPowerSeries p h}
    (hf : isCrossedMap V N (groupLikeCharacter hP)⁻¹ f) :
    isCrossedMap V N (groupLikeCharacter hP)⁻¹ fun y => a • openActionSubst p act σ (f (ρ σ⁻¹ y)) := by
  refine ⟨?_, fun v y => ?_, fun r hr => ?_⟩
  · exact ((continuous_galois_subst act σ).comp (hf.1.comp (hA.comp (Continuous.prodMk_right σ⁻¹)))).const_smul a
  · have hv : ρ σ⁻¹ v ∈ V := (hP.2.1 σ⁻¹ (act.G.inv_mem hσ) _).2 v.2
    have := hf.2.1 ⟨_, hv⟩ (ρ σ⁻¹ y)
    simp only [map_mul (ρ σ⁻¹), this, openActionSubst_add, openActionSubst_map_mul, smul_add]
    rw [inv_character_val_equivariant hP σ hσ ⟨_, hv⟩ v (by simp), mul_smul_comm]
  · simp only [hf.2.2 _ (hN σ⁻¹ r hr), openActionSubst_map_zero, smul_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
