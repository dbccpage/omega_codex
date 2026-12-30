import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.OrthogonalIntegralIdentity
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.AverageDecay
open ArtinGaloisProofs.DerivativeWordDecay (ComplexMatrixSpace₂ GLs OrthogonalGroupIntegral contDiffOn_Gf isOpen_GL borelSpace_realOrthogonalGroup orthogonalGroup_compactSpace orthogonalToComplexMatrix)
open ArtinGaloisProofs.UnitaryAverageTestFunction (uBorel u_compact u_det)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem iteratedFDeriv_comp_mul_unitary (a : ComplexMatrixSpace₂ N → ℂ) (k : ComplexUnitaryGroup N) (m : ℕ) (M : ComplexMatrixSpace₂ N) :
    iteratedFDeriv ℝ m (fun M => a (M * k)) M =
      (iteratedFDeriv ℝ m a (M * k)).compContinuousLinearMap
        (fun _ => ((UnitaryRightMulEquiv k : ComplexMatrixSpace₂ N ≃L[ℝ] ComplexMatrixSpace₂ N) : ComplexMatrixSpace₂ N →L[ℝ] ComplexMatrixSpace₂ N)) := by
  have h := (UnitaryRightMulEquiv k).iteratedFDerivWithin_comp_right a uniqueDiffOn_univ (Set.mem_univ (UnitaryRightMulEquiv k M)) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  exact h

theorem continuousOn_iteratedFDeriv_comp_mul_unitary {a : ComplexMatrixSpace₂ N → ℂ} (ha : ContDiffOn ℝ ∞ a (GLs N)) (m : ℕ) :
    ContinuousOn (fun p : ComplexMatrixSpace₂ N × ComplexUnitaryGroup N => iteratedFDeriv ℝ m (fun M => a (M * p.2)) p.1)
      (GLs N ×ˢ Set.univ) := by
  have c1 : ContinuousOn (iteratedFDeriv ℝ m a) (GLs N) :=
    (ha.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) isOpen_GL.uniqueDiffOn).congr
      fun M hM => (iteratedFDerivWithin_of_isOpen m isOpen_GL hM).symm
  have c2 : ContinuousOn (fun p : ComplexMatrixSpace₂ N × ComplexUnitaryGroup N => iteratedFDeriv ℝ m a (p.1 * p.2)) (GLs N ×ˢ Set.univ) :=
    c1.comp (continuous_fst.matrix_mul (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp => by
        show IsUnit (p.1 * (p.2 : ComplexMatrixSpace₂ N)).det
        rw [det_mul]; exact hp.1.mul (u_det p.2)
  have c3 : Continuous fun p : ComplexMatrixSpace₂ N × ComplexUnitaryGroup N =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin m => ComplexMatrixSpace₂ N)
        (fun _ : Fin m => ComplexMatrixSpace₂ N) ℂ (fun _ => ((UnitaryRightMulEquiv p.2 : ComplexMatrixSpace₂ N ≃L[ℝ] ComplexMatrixSpace₂ N) : ComplexMatrixSpace₂ N →L[ℝ] ComplexMatrixSpace₂ N)) :=
    (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => Rk_cont.comp continuous_snd)
  refine (c3.continuousOn.clm_apply c2).congr fun p _ => ?_
  rw [iteratedFDeriv_comp_mul_unitary]
  rfl

end ArtinGaloisProofs.AverageDecay
