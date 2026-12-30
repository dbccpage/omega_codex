import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  {ρ : H0 →* MulAut F} {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g) (hK : actionPreservesSubgroup p ρ H V)

theorem abelianizationMatrix_apply' (σ : padicInertiaSubgroup p) (h0 : σ ∈ H0) (hσ : σ ∈ H) (i j : Fin d) :
    abelianizationMatrix hg hK σ i j = padicAbelianization hg (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) j :=
  abelianizationMatrix_apply hg hK ⟨σ, h0⟩ hσ i j

theorem foxMatrix_apply' (σ : padicInertiaSubgroup p) (h0 : σ ∈ H0) (hσ : σ ∈ H) (i j : Fin d) :
    foxMatrix hg hK σ i j = padicFoxDerivative hg (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g j)) i :=
  foxMatrix_apply hg hK ⟨σ, h0⟩ hσ i j

theorem eventually_fixes_truncatedFoxDerivative (hAct : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hV : IsOpen (V : Set F)) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ (h0 : σ ∈ H0) (hσ : σ ∈ H) (i : Fin d),
      abelianizationModPow hg k (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) = abelianizationModPow hg k (g i) ∧
      truncatedFoxDerivative hg k (restrictedAutomorphism hK ⟨σ, h0⟩ hσ (g i)) = truncatedFoxDerivative hg k (g i) := by
  set W : Fin d → Set V := fun i =>
    {v | abelianizationModPow hg k v = abelianizationModPow hg k (g i) ∧ truncatedFoxDerivative hg k v = truncatedFoxDerivative hg k (g i)} with hW
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    ((abelianizationModPow_lc hg k).isOpen_fiber _).inter ((truncatedFoxDerivative_lc hg k).isOpen_fiber _)
  have hW'o : ∀ i, IsOpen (Subtype.val '' W i : Set F) := fun i =>
    hV.isOpenMap_subtype_val _ (hWo i)
  set T : Set H0 := ⋂ i, {σ : H0 | ρ σ (g i : F) ∈ Subtype.val '' W i} with hT
  have hTo : IsOpen T := isOpen_iInter_of_finite fun i =>
    (hW'o i).preimage (hAct.comp (continuous_id.prodMk continuous_const))
  have h1T : (1 : H0) ∈ T := by
    rw [hT, Set.mem_iInter]
    intro i
    exact ⟨g i, ⟨rfl, rfl⟩, by rw [map_one, MulAut.one_apply]⟩
  have hSo : IsOpen (Subtype.val '' T : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val _ hTo
  filter_upwards [hSo.mem_nhds ⟨1, h1T, rfl⟩] with σ hσS
  obtain ⟨σ', hσ'T, rfl⟩ := hσS
  intro h0 hσ i
  rw [hT, Set.mem_iInter] at hσ'T
  obtain ⟨v, hv, hvρ⟩ := hσ'T i
  have e : restrictedAutomorphism hK ⟨σ', h0⟩ hσ (g i) = v := Subtype.ext hvρ.symm
  rw [e]
  exact hv

theorem fox_matrices_action : foxMatricesAction p := by
  intro H0 F _ _ _ _ _ _ x y ρ hyp V H d g hV hH hHH0 hK hg
  obtain ⟨hH0, hF, hAct, -, -⟩ := hyp
  refine ⟨abelianizationMatrix hg hK, foxMatrix hg hK, ⟨hH, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro σ hσ τ hτ
    exact abelianizationMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [← toZModPow_eq_iff_pow_dvd_sub₂, abelianizationMatrix_apply' hg hK σ h0 hσH, padicAbelianization_spec,
      (hσn h0 hσH i).1, abelianizationModPow_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro σ hσ τ hτ
    exact foxMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [foxMatrix_apply' hg hK σ h0 hσH, ← Ideal.Quotient.eq, padicFoxDerivative_spec,
      (hσn h0 hσH j).2, truncatedFoxDerivative_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro σ hσ f hf i
    change f (restrictedAutomorphism hK σ hσ (g i)) = _
    rw [hom_eq_sum_mul_padicAbelianization hg f hf.2 (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous hf.1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abelianizationMatrix_apply hg hK σ hσ, mul_comm]
  · intro σ hσ ψ hψ φ hφ j
    change φ (restrictedAutomorphism hK σ hσ (g j)) = _
    rw [crossedHom_eq_sum_mul_evalPadicIntSeries p hF hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
      (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (padicFoxDerivative_lc hg) (binomialAbelianization_lc hg) ψ hψ φ hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxMatrix_apply hg hK σ hσ]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
