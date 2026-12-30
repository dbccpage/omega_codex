import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitIdentity.LeftInverseContinuity
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.IteratedOrbitIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt)
open ArtinGaloisProofs.InertOrbitalIntegrability (OrbitalSectionLowerLeftBlock OrbitalSectionLowerRightBlock OrbitalUnipotentUpperRightBlock orbitalSectionLowerLeftBlock_apply orbitalSectionLowerRightBlock_apply orbitalUnipotentUpperRightBlock_apply sub_u u_det barM_orbitalSectionLowerLeftBlock bar_blocks bar_one' bar_zero' blockTriangular_orbitalSectionLowerRightBlock orbitalSectionLowerRightBlock_apply_self det_orbitalSectionLowerRightBlock)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

open ArtinGaloisProofs.InertOrbitalIntegrability.jj (integ_of act_mul continuous_stabiliserQuotientSection continuous_psiM ul_mul_of_le ul_one_of_le box_cpt)

set_option synthInstance.maxHeartbeats 400000 in
theorem integ (h1r : 1 ≤ r) (h2r : 2 * r < n) (hjr : r < j) (hjn : j < n) (L : ℕ) (hL1 : 0 < L)
    (hjL : j + r = n + L) {ω : Q.x.Kˣ →* ℂˣ} {Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΨ : Q.Test ω Ψ)
    (g : Q.x.G r) :
    Integrable (fun q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) =>
      Ψ (Q.act (Q.LowerTranslatedPoint n r j L q.1) (Q.uP n r (j - 1) q.2 * Q.ul n g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q.2)))
      ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ n r (j - 1))) := by
  haveI := Q.Dx.haar
  haveI := Q.Dy.haar
  have h : r ≤ n := by omega
  have hm : n - r = (n - 2 * r) + r ∧ 0 < r := ⟨by omega, by omega⟩
  have hL : L ≤ r := by omega
  have hg : IsUnit g.val.det := Matrix.isUnits_det_units g
  have e : (fun q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) =>
      Ψ (Q.act (Q.LowerTranslatedPoint n r j L q.1) (Q.uP n r (j - 1) q.2 * Q.ul n g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q.2))) = fun q =>
      Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) * Q.uP n r (j - 1) q.2 *
        Q.ul n g.val)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q.2)) := by
    funext q; rw [act_Ty_eq_act_sX_nRow_mul, Matrix.mul_assoc]
  rw [e, QL.muJ]
  haveI : OpensMeasurableSpace ((TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) := inferInstance
  haveI : SecondCountableTopology ((TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) :=
    inferInstance
  haveI : OpensMeasurableSpace ((TYd n r (j - 1) → Q.y.K) × ((TYk n r (j - 1) → Q.x.K) ×
    (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) := inferInstance
  haveI : SecondCountableTopology ((TYd n r (j - 1) → Q.y.K) × ((TYk n r (j - 1) → Q.x.K) ×
    (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))) := inferInstance
  haveI : OpensMeasurableSpace (Q.SectionCoordinates n r (j - 1)) := inferInstance
  haveI : SecondCountableTopology (Q.SectionCoordinates n r (j - 1)) := inferInstance
  haveI : OpensMeasurableSpace ((Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) := inferInstance
  haveI c0 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  haveI d0 : SFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx) := inferInstance
  haveI c1 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx) := inferInstance
  haveI d1 : SFinite (Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx) := inferInstance
  haveI c2 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  haveI d2 : SFinite ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)) := inferInstance
  haveI c3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) := inferInstance
  haveI d3 : SFinite (Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx) := inferInstance
  haveI c4 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx))) := inferInstance
  haveI d4 : SFinite ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx))) := inferInstance
  haveI c5 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) := inferInstance
  haveI d5 : SFinite (Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx) := inferInstance
  haveI c6 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)))) := inferInstance
  haveI d6 : SFinite ((Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx)))) := inferInstance
  haveI c7 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin L => Q.Dy.dx) := inferInstance
  haveI d7 : SFinite (Measure.pi fun _ : Fin L => Q.Dy.dx) := inferInstance
  haveI c8 : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : Fin L => Q.Dy.dx).prod
    ((Measure.pi fun _ : Fin (j - 1 - r) × Fin r => Q.Dy.dx).prod
    ((Measure.pi fun _ : TYd n r (j - 1) => Q.Dy.dx).prod ((Measure.pi fun _ : TYk n r (j - 1) => Q.Dx.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.Dx.dx))))) := inferInstance
  have cuP : Continuous fun p : Q.SectionCoordinates n r (j - 1) => Q.uP n r (j - 1) p := continuous_stabiliserQuotientSection Q
  have cN : Continuous fun y : Fin L → Q.y.K => Q.nRow n r j (-(Q.δv • Q.zc r L y)) := by
    have hf := Q.e.cont
    refine continuous_pi fun i => continuous_pi fun c => ?_
    simp only [QL.nRow, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, QL.zc]
    split_ifs <;> fun_prop
  have hu : IsUnit (Q.ul n g.val).det := by
    refine IsUnit.of_mul_eq_one (Q.ul n g.val⁻¹).det ?_
    rw [← det_mul, ← ul_mul_of_le Q h, mul_nonsing_inv _ hg, ul_one_of_le Q h, det_one]
  refine integ_of Q _ hΨ _ (fun q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1) =>
      Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) * Q.uP n r (j - 1) q.2 * Q.ul n g.val)
    (((cN.comp continuous_fst).matrix_mul (cuP.comp continuous_snd)).matrix_mul continuous_const)
    (fun q => by simp only [QL.uP]; rw [det_mul, v_det Q h (by omega), one_mul]; exact hu)
    (fun q => conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q.2)))
    (Complex.continuous_conj.comp ((continuous_psiM Q).comp (cuP.comp continuous_snd))) ?_
  intro M
  have cA : Continuous fun S : Matrix (Fin n) (Fin n) Q.x.K => Q.act S (Q.ul n g.val⁻¹) := by
    simp only [QL.act]; exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ⟨(rec Q h hm L (by omega) hjn hL ∘ fun S => Q.act S (Q.ul n g.val⁻¹)) '' {S | ∀ a b, ‖S a b‖ ≤ M},
    (box_cpt M).image ((continuous_recovery Q h hm L (by omega) hjn hL).comp cA), fun q hq => ⟨_, hq, ?_⟩⟩
  simp only [Function.comp]
  rw [← act_mul, Matrix.mul_assoc (Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) * Q.uP n r (j - 1) q.2) (Q.ul n g.val),
    ← ul_mul_of_le Q h, mul_nonsing_inv _ hg, ul_one_of_le Q h, Matrix.mul_one, rec_eq Q h hm L _ hjn hL hL1 hjL h2r]

end ArtinGaloisProofs.IteratedOrbitIntegrability
