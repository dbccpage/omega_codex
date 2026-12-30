import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.ArchimedeanRestriction
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.RegularClassVectors AutomorphicCohomology.ConvolutionPairLinearity AutomorphicCohomology.GelfandInvariantCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.WignerCasimirEigenvalue
open ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN Frm IsSmoothForm rightDerivative Form dExt dCod SqI formSmoothing)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem entry_mem_casimirEigenspace (u : GeneralLinearDatum₂ l) {x : Finset (ιN E n) × δN l → SmoothVectorEstimates.SmoothVectors₄ (SymmetricSpaceGL₂ E n) (piL u.d.g)} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL u.d.g) u.w)
    (d0 : SmoothVectorEstimates.dd (piL u.d.g) u.w x = 0) (s0 : SmoothVectorEstimates.ds (piL u.d.g) u.w x = 0) (i : (A0 E n).I) (p) :
    (x p).1 ∈ SmoothVectorEstimates.WeakCasimirEigenspace (complexGLSymmetricSpace (n + 1)) (πL u i) (u.c i).cas := by
  have h := AutomorphicCohomology.LaplacianCasimirEntries.casimir_entry_of_harmonic hx d0 s0 i p
  have r := SmoothVectorEstimates.CasimirAdjointGraph.sm (UnitaryBaseChange.Sw.ent i (x p))
  rw [h] at r
  exact r
theorem correspondingEntries_congr_right {u : GeneralLinearDatum₂ l} {X : Finset (ιN E n) × δN l → QuotientL2Space u.d.g} {c : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)} {i p} {c0 : ℝ}
    {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {v v' : V (πL u i) c0} (h : CorrespondingEntries u X c i p c0 F v) (e : v = v') : CorrespondingEntries u X c i p c0 F v' := e ▸ h
section G
variable (u : GeneralLinearDatum₂ l) {c : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)} {x : Finset (ιN E n) × δN l → SmoothVectorEstimates.SmoothVectors₄ (SymmetricSpaceGL₂ E n) (piL u.d.g)}
  (hX : IsFunctionClass u.d.g (SmoothVectorEstimates.val x) c) (hR : RegularClass (SymmetricSpaceGL₂ E n) u.d.g (SmoothVectorEstimates.val x) c (SmoothVectorEstimates.val x) c) (cy : ∀ y, Continuous fun z => c (z, y))
  (i : (A0 E n).I) (dW : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℝ] Matrix (fN l i) (fN l i) ℂ) (hw : ∀ Z, (u.c i).dW Z = dW Z.1)
  (hL : IsRealLieHom (A := Matrix _ _ ℂ) dW) (lam lam' : Fin (n + 1) → ℂ)
  (v : ∀ m, ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam m • 1 ∧ ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam' m • 1)
include hX hR cy hw hL v in
theorem gelfand_trace_eigen (xV : Finset (Sy.ιP (n + 1)) × fN l i → V (πL u i) (u.c i).cas) (hxs : SmoothCochain (πL u i) (u.c i).cas xV ∈ SmoothVectorEstimates.SmoothInvariantCochains (πL u i) (u.c i))
    (q) (p) (hv : (xV q).1.1 = SmoothVectorEstimates.val x p) (m : ℕ) :
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam m • (fun z => c (u.d.g.e z) p) ∧
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam' m • (fun z => c (u.d.g.e z) p) := by
  have r0 : CorrespondingEntries u (SmoothVectorEstimates.val x) c i p (u.c i).cas (fun z => c (u.d.g.e z) p) (xV q) := ⟨_, _, hR, rfl, hv⟩
  obtain ⟨g1, g2⟩ := gelfand_invariants_casimir_eigenspace (πL u i) (u.c i).cas (u.c i) dW hw rfl hL lam lam' v xV hxs m q
  constructor
  · exact (correspondingEntries_congr_right (r0.correspondingEntries_trace_pow cy (CorrespondingEntries.hol cy) m) g1).inj hX (r0.smul _)
  · exact (correspondingEntries_congr_right (r0.correspondingEntries_trace_pow cy (CorrespondingEntries.anti cy) m) g2).inj hX (r0.smul _)
include hX hR cy hw hL v in
theorem gelfand_invariants_eigenvalue (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL u.d.g) u.w) (d0 : SmoothVectorEstimates.dd (piL u.d.g) u.w x = 0) (s0 : SmoothVectorEstimates.ds (piL u.d.g) u.w x = 0) (p) (m : ℕ) :
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam m • (fun z => c (u.d.g.e z) p) ∧
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam' m • (fun z => c (u.d.g.e z) p) := by
  obtain ⟨e0, he⟩ : ∃ e0, UnitaryBaseChange.Sw.eJ e0 = p := ⟨_, Equiv.apply_symm_apply _ _⟩
  have ee : UnitaryBaseChange.Sw.eJ (Function.update e0 i (e0 i)) = p := by rw [Function.update_eq_self]; exact he
  exact gelfand_trace_eigen u hX hR cy i dW hw hL lam lam' v
    (fun q => ⟨UnitaryBaseChange.Sw.slS (S := fun _ : (A0 E n).I => complexGLSymmetricSpace (n + 1)) (s := -1) (hs := Or.inr rfl) (hS := generalLinearSymmetricSpace_sign (n + 1) _) (δ := fN l) x i e0 q,
      entry_mem_casimirEigenspace u hx d0 s0 i _⟩) (UnitaryBaseChange.Sw.slice_mem_cochains hx i e0) (e0 i) p (congrArg (fun q => (x q).1) ee) m
end G
end ArtinGaloisProofs.WignerCasimirEigenvalue
