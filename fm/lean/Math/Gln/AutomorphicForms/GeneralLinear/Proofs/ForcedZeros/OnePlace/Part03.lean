import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.AwayFromPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ForcedZeros.CompactMeanLocalFactor := by
  intro _ hc hm k _ _ _ m v S t κ₀ A b J _ κ C₀ B r₁ E Ev ϖ hv ht hκ hfac hCv hLoc hϖ hsum
  have hC := hc k m
  have p1 : ∀ g, factoredIntegrandTerm v A (ml v κ C₀) 0 g * b (awayFromPlace v g) = mv v κ (fun g => A g * b g) g := by
    intro g
    unfold factoredIntegrandTerm mv ml
    rw [if_pos rfl]
    have e : ∀ j, A (g * finitePlaceEmbedding v (κ j)) * b (g * finitePlaceEmbedding v (κ j)) = C₀ (gv v g * κ j) * (A (awayFromPlace v g) * b (awayFromPlace v g)) := fun j => by
      have e1 : g * finitePlaceEmbedding v (κ j) = awayFromPlace v g * finitePlaceEmbedding v (gv v g * κ j) := by
        rw [map_mul, ← mul_assoc, awayFromPlace_mul_localEmbedding]
      rw [e1]; exact hfac _ _ (localComponent_ofv_eq_one hC v g)
    simp only [e]
    rw [← Finset.sum_mul]; ring
  refine ⟨p1, ?_⟩
  have hfun : (fun g => factoredIntegrandTerm v A (ml v κ C₀) 0 g * b (awayFromPlace v g)) = mv v κ (fun g => A g * b g) := funext p1
  intro u hu
  by_cases huv : u = v
  · subst huv
    have hr : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hCv.one.1.ne'
    refine ⟨ϖ, fun l => ml u κ C₀ (dg fun j => ϖ ^ l j) / r₁, hϖ, fun g l hg => ?_, fun X L hX hL => ?_⟩
    · have hgt : gv u (dg t : G k m) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm u t ht
      have e1 : gv u (dg t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = (dg fun j => ϖ ^ l j) * gv u g := by
        rw [map_mul, map_mul, hgt, one_mul, (hC.jF u _).2.1]
      have e2 : gv u (dg t * g) = 1 * gv u g := by rw [map_mul, hgt]
      have e3 : awayFromPlace u (dg t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = awayFromPlace u (dg t * g) := by
        apply awayFromPlace_ext hC
        · rw [map_mul, map_mul, map_mul, (hC.jF u _).1, mul_one]
        · intro w hw; rw [map_mul, map_mul, map_mul, (hC.jF u _).2.2 w hw, mul_one]
      unfold factoredIntegrandTerm
      beta_reduce
      rw [if_pos rfl, if_pos rfl, e1, e2, e3, hCv.inK _ _ hg, hCv.inK _ _ hg, hCv.one.2]
      field_simp
    · rw [Function.update_self]; exact hsum X L hX hL
  · have hu' : u ∉ insert v S := fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · exact huv h
      · exact hu h
    obtain ⟨ϖu, cu, hU, hH, hs⟩ := hLoc u hu'
    refine ⟨ϖu, cu, hU, fun g l hg => ?_, fun X L hX hL => ?_⟩
    · rw [hfun]
      unfold mv
      rw [mul_left_comm (cu l), Finset.mul_sum (a := cu l)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hH (g * finitePlaceEmbedding v (κ j)) l (by rw [map_mul, (hC.jF v _).2.2 u huv, mul_one]; exact hg)
      simp only [mul_assoc] at this ⊢
      exact this
    · rw [Function.update_of_ne huv]; exact hs X L hX hL

end GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceThird
