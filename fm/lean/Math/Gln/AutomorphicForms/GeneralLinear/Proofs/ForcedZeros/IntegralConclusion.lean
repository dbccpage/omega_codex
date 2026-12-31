import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.UnipotentComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroIntegralConclusion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v2

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → RankinSelbergIntegrals.GaugeBoundedProductIntegral → RankinSelbergIntegrals.St_end → ForcedZeros.CompactMeanIntegrable → ForcedZeros.CompactMeanFamily → ForcedZeros.CompactMeanLocalFactor → ForcedZeros.ContinuationOfFactoredIntegral := by
  intro hb hc hm hI hend hvC hvF hvL k _ _ _ m κ₀ R hm0 hκ₀ hR
  obtain ⟨ε, hε0, hε1, hE⟩ := hend k m κ₀ R hm0 hκ₀ hR
  refine ⟨ε, hε0, hε1, ?_⟩
  intro v S t ε₁ ε' Kb M M' M₀ K W₀ s₀ A b b₀ J _ κ C₀ B r₁ E Ev ϖ P K' hv hε₁ hε' hW₀ hb₀ hs₀ hM' hFm hKb hnear hbk hmeas hinv hinvn hJ hκ hfac hCv hLoc hϖ hsum hCont
  have hC := hc k m
  have hr : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hCv.one.1.ne'
  obtain ⟨p1, hLoc'⟩ := hvL k m v S t κ₀ A b J κ C₀ B r₁ E Ev ϖ hv hFm.tv hκ hfac hCv hLoc hϖ hsum
  have hfun : (fun g => factoredIntegrandTerm v A (ml v κ C₀) 0 g * b (awayFromPlace v g)) = mv v κ (fun g => A g * b g) := funext p1
  have hFam := hvF k m v S t ε₁ ε' M M' M₀ K W₀ A (ml v κ C₀) B r₁ hv hFm hCv
  obtain ⟨CI, hCI⟩ := hI k m κ₀ R M₀ K Kb hm0 hκ₀
  have hint := (hCI A b (fun N => (hFm.ga N).2) hKb hmeas hinvn).1
  have hCont' := hvC k m v J κ (fun g => A g * b g) κ₀ s₀ P K' hJ hκ hmeas hinv hint hCont
  obtain ⟨C, hCe⟩ := hE t ε' Kb M₀ (fun N => B * K N) (r₁ * W₀) s₀ ‖b₀‖ hε' (mul_ne_zero hr hW₀) (norm_pos_iff.2 hb₀) hs₀
  have hgt : gv v (dg t : G k m) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm v t hFm.tv
  refine ⟨_, hCe S ε₁ M M' (factoredIntegrandTerm v A (ml v κ C₀)) (fun g => b (awayFromPlace v g)) b₀ (Function.update E v Ev) P K' hε₁ hM' hFam (fun g => hKb _) le_rfl
    (fun σ hσ => ?_) (fun y g hy => ?_) ?_ ?_ ?_ hLoc' (by rw [hfun]; exact hCont')⟩
  · have : gv v (dg t * σ) = 1 := by rw [map_mul, hgt, one_mul]; exact hσ.2.1 v hv
    show ‖b (awayFromPlace v (dg t * σ)) - b₀‖ ≤ _
    rw [awayFromPlace_eq_self_of_component_eq_one hC v _ this]; exact hnear σ hσ
  · show b (awayFromPlace v (g * y)) = b (awayFromPlace v g)
    rw [awayFromPlace_mul hC]
    refine hbk _ _ ⟨by rw [archComponent_ofv hC]; exact hy.1, fun u hu => ?_, fun u => ?_⟩
    · by_cases huv : u = v
      · subst huv; exact localComponent_ofv_eq_one hC u y
      · rw [localComponent_awayFromPlace_of_ne hC v u huv]
        refine hy.2.1 u fun h => hu fun h' => h ?_
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 h') with h'' | h''
        · exact absurd h'' huv
        · exact h''
    · by_cases huv : u = v
      · subst huv; rw [localComponent_ofv_eq_one hC]; exact ⟨one_mem _, fun a b => by simp⟩
      · rw [localComponent_awayFromPlace_of_ne hC v u huv]; exact hy.2.2 u
  · rw [hfun]
    unfold mv
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hmeas.comp (continuous_mul_const _).measurable)
  · rw [hfun]
    intro y g hy
    unfold mv
    simp only [mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hinv y _ hy
  · intro y g hy
    show ‖factoredIntegrandTerm v A (ml v κ C₀) 0 (y * g)‖ = ‖factoredIntegrandTerm v A (ml v κ C₀) 0 g‖
    unfold factoredIntegrandTerm
    rw [if_pos rfl, if_pos rfl, norm_mul, norm_mul, awayFromPlace_mul hC, map_mul]
    have hy' : Uni y := ((hm (Ad k) m).z0 y).2.1.2 hy
    have hz : IsUnipotentTrivialColumns₂ 0 (awayFromPlace v y) := ((hm (Ad k) m).z0 _).2.1.1 (unipotent_awayFromPlace (hb k) hC v y hy')
    have h5 : ‖A (awayFromPlace v y * awayFromPlace v g)‖ = ‖A (awayFromPlace v g)‖ := hinvn _ _ hz
    rw [hCv.inN _ _ (unipotent_localComponent_of_unipotent₂ v y hy'), h5]

end GeneralLinearForms.Proofs₂.ForcedZeroIntegralConclusion
