import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.PairingSesquilinearity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.effective_pair_entry_bound_of_trace_le
open ArtinGaloisProofs.effective_pair_entry_bound_of_trace_le
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem pairNOf : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairingNonHeckeClauses → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HeckeAdjointTransfer → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HeckeAdjointAction → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairing := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactHarmonicPairing
  intro h1245 hA hB hIn Q _ Uw S A M i cl hr hcl hhr
  obtain ⟨q1, q2, q4, q5⟩ := h1245 hIn Q Uw S A M i cl hr hcl hhr
  refine ⟨q1, q2, fun c c' t hc hc' e y hy => ?_, q4, q5⟩
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  have CA := hCalc _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
  have hT := M.a'.mem t
  have hk := ((CA.2.1 c hc.1).2.2.2.2.2.2.2.1 _ hT)
  have dH : AutomorphicCohomology.HasFormDegree i (AutomorphicCohomology.heckeActionForm (M.a'.op t) c) := fun x p hp => by
    show ArithmeticGroupCohomology.transl _ (M.a'.op t) (fun y => c (x.1, y)) x.2 p = 0
    generalize M.a'.op t = T0
    induction T0 using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g a => simp [ArithmeticGroupCohomology.transl_single, hc.2.1 _ p hp]
  have eH : AutomorphicCohomology.dExt M.u.w (AutomorphicCohomology.heckeActionForm (M.a'.op t) c) = 0 := by
    rw [hk.2.1, hc.2.2.1]
    funext x
    show ArithmeticGroupCohomology.transl _ (M.a'.op t) (fun y => (0 : ThetaMeasures.Z.WeightModelForms M) (x.1, y)) x.2 = 0
    rw [show (fun y => (0 : ThetaMeasures.Z.WeightModelForms M) (x.1, y)) = 0 from rfl, map_zero]
    rfl
  have cH : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i (AutomorphicCohomology.heckeActionForm (M.a'.op t) c) := ⟨hk.1, dH, eH, hk.2.2.2 hc.2.2.2⟩
  have e0 : AutomorphicCohomology.dExt M.u.w (0 : ThetaMeasures.Z.WeightModelForms M) = 0 := by
    funext x; simp [AutomorphicCohomology.dExt, AutomorphicCohomology.rightDerivative]
  have c0 : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i (0 : ThetaMeasures.Z.WeightModelForms M) := ⟨AutomorphicCohomology.HarmonicSurjectivity.form_zero, fun _ _ _ => rfl, e0, AutomorphicCohomology.HarmonicSurjectivity.cpt_zero⟩
  have z0 : cl 0 = 0 := (hcl.ker 0 c0.1 c0.2.1 e0).2 ⟨0, AutomorphicCohomology.HarmonicSurjectivity.form_zero, e0⟩
  have eq : cl c' = algebraMap ℂ M.T 1 • cl (AutomorphicCohomology.heckeActionForm (M.a'.op t) c) + cl 0 := by
    rw [map_one, one_smul, z0, add_zero, hcl.hk c t hc.1 hc.2.1 hc.2.2.1, e]
  have r1 := q1 _ 0 c' 1 cH c0 hc' eq y hy
  rw [r1, hA hIn Q Uw S A M i hr hhr _ c hc y hy, hB hIn Q Uw S A M i hr hhr c t hc y hy]
  simp [AutomorphicCohomology.formInnerProduct]
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.effective_pair_entry_bound_of_trace_le
