import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.AffineSimplex
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

def OperatorNormMatrix (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

instance (N : ℕ) : NormedRing (OperatorNormMatrix N) := Matrix.linftyOpNormedRing
instance (N : ℕ) : NormedAlgebra ℝ (OperatorNormMatrix N) := Matrix.linftyOpNormedAlgebra
instance (N : ℕ) : FiniteDimensional ℝ (OperatorNormMatrix N) := Module.Finite.of_basis (Pi.basis fun _ : Fin N =>
  Pi.basis fun _ : Fin N => Complex.basisOneI)
instance (N : ℕ) : CompleteSpace (OperatorNormMatrix N) := FiniteDimensional.complete ℝ _

theorem pairFormDerivative_holds : PairFormDerivative := by
  intro K _ _ N X x hx x' hx'
  have hu : ∀ σ : X.Φ, @IsUnit (OperatorNormMatrix N) _ (hm (x σ)) := fun σ =>
    (Matrix.isUnit_iff_isUnit_det _).2 (hx σ).det_pos.ne'.isUnit
  let Hs : X.Φ → X.H →L[ℝ] OperatorNormMatrix N := fun σ => LinearMap.toContinuousLinearMap
    { toFun := fun y => (hm (y σ) : OperatorNormMatrix N), map_add' := fun a b => hermitianMatrix_add₃ _ _, map_smul' := fun r a => hermitianMatrix_smul₂ r _ }
  let ev : Fin N → Fin N → OperatorNormMatrix N →L[ℝ] ℂ := fun a b => LinearMap.toContinuousLinearMap
    { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hHs : ∀ σ y, Hs σ y = hm (y σ) := fun σ y => rfl
  have hev : ∀ a b (M : OperatorNormMatrix N), ev a b M = M a b := fun a b M => rfl
  let e : X.ι → X.ι → X.H × X.H → ℂ := fun i j p => if i.1 = j.1 then
    ev i.2.2 j.2.2 (Hs i.1 p.2) * ev j.2.1 i.2.1 (Ring.inverse (Hs i.1 p.1)) else 0
  have hF : (fun p : X.H × X.H => F0 X p.1 p.2) = fun p i j => e i j p := by
    funext p i j
    simp only [F0, Setup.form, e, hHs, hev, Matrix.of_apply, Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have hd : ∀ i j : X.ι, HasFDerivAt (e i j) (if i.1 = j.1 then
      (ev i.2.2 j.2.2 (Hs i.1 x')) • ((ev j.2.1 i.2.1).comp ((-ContinuousLinearMap.mulLeftRight ℝ (OperatorNormMatrix N)
        (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1))) (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1)))).comp ((Hs i.1).comp (ContinuousLinearMap.fst ℝ _ _)))) +
      (ev j.2.1 i.2.1 (Ring.inverse (Hs i.1 x))) • ((ev i.2.2 j.2.2).comp ((Hs i.1).comp (ContinuousLinearMap.snd ℝ _ _)))
      else 0) (x, x') := by
    intro i j
    by_cases hij : i.1 = j.1
    · simp only [e, if_pos hij]
      obtain ⟨u, hu'⟩ := hu i.1
      have d1 : HasFDerivAt (fun p : X.H × X.H => ev i.2.2 j.2.2 (Hs i.1 p.2))
          ((ev i.2.2 j.2.2).comp ((Hs i.1).comp (ContinuousLinearMap.snd ℝ _ _))) (x, x') :=
        (ev i.2.2 j.2.2).hasFDerivAt.comp (x, x') ((Hs i.1).hasFDerivAt.comp (x, x') hasFDerivAt_snd)
      have dinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
      rw [hu'] at dinv
      have hx1 : (Hs i.1) (x, x').1 = hm (x i.1) := rfl
      have d2 : HasFDerivAt (fun p : X.H × X.H => ev j.2.1 i.2.1 (Ring.inverse (Hs i.1 p.1)))
          ((ev j.2.1 i.2.1).comp ((-ContinuousLinearMap.mulLeftRight ℝ (OperatorNormMatrix N)
            (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1))) (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1)))).comp
            ((Hs i.1).comp (ContinuousLinearMap.fst ℝ _ _)))) (x, x') := by
        have hinv : (↑u⁻¹ : OperatorNormMatrix N) = @Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1)) := by
          rw [← hu', Ring.inverse_unit]
        rw [← hinv]
        have d3 : HasFDerivAt (fun p : X.H × X.H => Hs i.1 p.1) ((Hs i.1).comp (ContinuousLinearMap.fst ℝ X.H X.H))
            (x, x') := (Hs i.1).hasFDerivAt.comp (x, x') (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, x') : X.H × X.H)))
        have h5 : HasFDerivAt (@Ring.inverse (OperatorNormMatrix N) _)
            (-ContinuousLinearMap.mulLeftRight ℝ (OperatorNormMatrix N) ↑u⁻¹ ↑u⁻¹) (Hs i.1 (x, x').1) := by
          have h6 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
          rw [hu'] at h6
          exact h6
        have d4 := HasFDerivAt.comp (x, x') h5 d3
        exact (ev j.2.1 i.2.1).hasFDerivAt.comp (x, x') d4
      exact d1.mul d2
    · simp only [e, if_neg hij]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) ((x, x') : X.H × X.H)
  have hD : HasFDerivAt (fun p : X.H × X.H => F0 X p.1 p.2) (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.pi fun j => if i.1 = j.1 then
      (ev i.2.2 j.2.2 (Hs i.1 x')) • ((ev j.2.1 i.2.1).comp ((-ContinuousLinearMap.mulLeftRight ℝ (OperatorNormMatrix N)
        (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1))) (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1)))).comp ((Hs i.1).comp (ContinuousLinearMap.fst ℝ _ _)))) +
      (ev j.2.1 i.2.1 (Ring.inverse (Hs i.1 x))) • ((ev i.2.2 j.2.2).comp ((Hs i.1).comp (ContinuousLinearMap.snd ℝ _ _)))
      else 0) (x, x') := by
    rw [hF]
    refine hasFDerivAt_pi.2 fun i => ?_
    refine hasFDerivAt_pi.2 fun j => ?_
    exact hd i j
  have hcd : ∀ i j : X.ι, ContDiffAt ℝ ∞ (e i j) (x, x') := by
    intro i j
    by_cases hij : i.1 = j.1
    · simp only [e, if_pos hij]
      obtain ⟨u, hu'⟩ := hu i.1
      have hc1 : ContDiffAt ℝ ∞ (fun p : X.H × X.H => Ring.inverse (Hs i.1 p.1)) (x, x') := by
        have h0 : ContDiffAt ℝ ∞ (@Ring.inverse (OperatorNormMatrix N) _) (u : OperatorNormMatrix N) := contDiffAt_ringInverse ℝ u
        rw [hu'] at h0
        exact h0.comp (x, x') ((Hs i.1).contDiff.comp contDiff_fst).contDiffAt
      exact (((ev i.2.2 j.2.2).contDiff.comp ((Hs i.1).contDiff.comp contDiff_snd)).contDiffAt).mul
        ((ev j.2.1 i.2.1).contDiff.contDiffAt.comp (x, x') hc1)
    · simp only [e, if_neg hij]
      exact contDiffAt_const
  refine ⟨?_, fun w => ?_⟩
  · rw [hF]
    exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hcd i j
  · rw [hD.fderiv]
    funext i j
    simp only [ContinuousLinearMap.pi_apply, Setup.formDerivative]
    by_cases hij : i.1 = j.1
    · simp only [if_pos hij, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hHs, hev, smul_eq_mul,
        Matrix.nonsing_inv_eq_ringInverse, Matrix.neg_apply]
      have key : ∀ v : X.H × X.H, ((ev j.2.1 i.2.1).comp ((-ContinuousLinearMap.mulLeftRight ℝ (OperatorNormMatrix N)
          (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1))) (@Ring.inverse (OperatorNormMatrix N) _ (hm (x i.1)))).comp ((Hs i.1).comp (ContinuousLinearMap.fst ℝ _ _)))) v =
          -((Ring.inverse (hm (x i.1)) * hm (v.1 i.1) * Ring.inverse (hm (x i.1))) j.2.1 i.2.1) := fun v => rfl
      rw [key]
      show hm (x' i.1) i.2.2 j.2.2 * _ + _ * hm (w.2 i.1) i.2.2 j.2.2 = _
      ring_nf
      congr 1
      rw [mul_comm]
      rfl
    · simp only [if_neg hij, ContinuousLinearMap.zero_apply]

end ArtinGaloisProofs.z6cyc2
