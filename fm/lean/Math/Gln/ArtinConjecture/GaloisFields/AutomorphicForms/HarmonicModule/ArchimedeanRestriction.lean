import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CasimirEigenvalue
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.GelfandInvariants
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
abbrev πL (u : GeneralLinearDatum₂ l) (i : (A0 E n).I) : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin (n + 1)) ℂ) :=
  (piL u.d.g).comp (MonoidHom.mulSingle (fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i) (continuous_mulSingle (A := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i)
def zi (i : (A0 E n).I) (Xm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : (SymmetricSpaceGL₂ E n).g :=
  SP.sg (fun _ : (A0 E n).I => (complexGLSymmetricSpace (n + 1)).toLG) i (mt Xm)
theorem exp_single_eq_mulSingle (i : (A0 E n).I) (Xm) (t : ℝ) :
    (SymmetricSpaceGL₂ E n).ex (zi i Xm) t = Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i (AutomorphicRepresentationsGL.matrixExpGL Xm t) :=
  SP.exp_lieSingle (fun _ : (A0 E n).I => (complexGLSymmetricSpace (n + 1)).toLG) i (mt Xm) t
theorem derivedAction_single (u : GeneralLinearDatum₂ l) (i : (A0 E n).I) (Xm) (v : QuotientL2Space u.d.g) :
    (SymmetricSpaceGL₂ E n).DL (piL u.d.g) (zi i Xm) v = (complexGLSymmetricSpace (n + 1)).DL (πL u i) (mt Xm) v := by
  unfold Sym.DL
  rw [show (fun t => (piL u.d.g).ρ ((SymmetricSpaceGL₂ E n).ex (zi i Xm) t) v) = fun t => (πL u i).ρ ((complexGLSymmetricSpace (n + 1)).ex (mt Xm) t) v from
    funext fun t => by rw [exp_single_eq_mulSingle]; rfl]
section rel
variable (u : GeneralLinearDatum₂ l) (X : Finset (ιN E n) × δN l → QuotientL2Space u.d.g) (c : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)) (i : (A0 E n).I)
  (p : Finset (ιN E n) × δN l) (c0 : ℝ)
def CorrespondingEntries (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (v : V (πL u i) c0) : Prop :=
  ∃ Y f, RegularClass (SymmetricSpaceGL₂ E n) u.d.g X c Y f ∧ (F = fun x => f (u.d.g.e x) p) ∧ v.1.1 = Y p
variable {u X c i p c0} {F F' : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {v v' : V (πL u i) c0}
theorem CorrespondingEntries.lie (cy : ∀ y, Continuous fun x => c (x, y)) (h : CorrespondingEntries u X c i p c0 F v) (Xm) :
    CorrespondingEntries u X c i p c0 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) Xm F) (LieAlgebraAction (πL u i) c0 Xm v) := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  refine ⟨_, _, hr.der cy (zi i Xm), lie_dRt u.d (smth_of_regularClass cy hr) i Xm (zi i Xm) (exp_single_eq_mulSingle i Xm) p, ?_⟩
  rw [dV_val_eq_dL, hv, derivedAction_single]
theorem CorrespondingEntries.add (cy : ∀ y, Continuous fun x => c (x, y)) (h : CorrespondingEntries u X c i p c0 F v) (h' : CorrespondingEntries u X c i p c0 F' v') :
    CorrespondingEntries u X c i p c0 (F + F') (v + v') := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  obtain ⟨Y', f', hr', rfl, hv'⟩ := h'
  exact ⟨_, _, regularClass_add cy hr hr', rfl, by simp [hv, hv']⟩
theorem CorrespondingEntries.smul (s : ℂ) (h : CorrespondingEntries u X c i p c0 F v) : CorrespondingEntries u X c i p c0 (s • F) (s • v) := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  exact ⟨_, _, regularClass_smul s hr, rfl, by simp [hv]⟩
theorem CorrespondingEntries.zero (h : CorrespondingEntries u X c i p c0 F v) : CorrespondingEntries u X c i p c0 0 0 := by
  simpa using h.smul 0
theorem CorrespondingEntries.sum (cy : ∀ y, Continuous fun x => c (x, y)) (h0 : CorrespondingEntries u X c i p c0 F v) {T : Type} (s : Finset T)
    {Fs : T → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {vs : T → V (πL u i) c0} (h : ∀ t, CorrespondingEntries u X c i p c0 (Fs t) (vs t)) :
    CorrespondingEntries u X c i p c0 (∑ t ∈ s, Fs t) (∑ t ∈ s, vs t) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add cy ih
theorem CorrespondingEntries.inj (hX : IsFunctionClass u.d.g X c) (h : CorrespondingEntries u X c i p c0 F v) (h' : CorrespondingEntries u X c i p c0 F' v) : F = F' := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  obtain ⟨Y', f', hr', rfl, hv'⟩ := h'
  obtain ⟨φ, a, b⟩ := hr.cls hX p
  obtain ⟨φ', a', b'⟩ := hr'.cls hX p
  have e : φ = φ' := hilbertEmbedding_injective (hSig0 u.d.g) u.d.g.hD (a.trans (hv.symm.trans (hv'.trans a'.symm)))
  funext x
  rw [← b x, ← b' x, e]
theorem CorrespondingEntries.pw (cy : ∀ y, Continuous fun x => c (x, y)) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Module.End ℂ (V (πL u i) c0))}
    {Eo : Fin (n + 1) → Fin (n + 1) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)}
    (hE : ∀ a b F v, CorrespondingEntries u X c i p c0 F v → CorrespondingEntries u X c i p c0 (Eo a b F) (M a b v)) (m : ℕ) (a b) (h : CorrespondingEntries u X c i p c0 F v) :
    CorrespondingEntries u X c i p c0 (TwistedTraceFormula.S.pw Eo m a b F) ((M ^ m) a b v) := by
  induction m generalizing a b with
  | zero =>
    simp only [TwistedTraceFormula.S.pw, pow_zero, Matrix.one_apply]
    split_ifs
    · exact h
    · exact h.zero
  | succ m ih =>
    simp only [TwistedTraceFormula.S.pw, pow_succ', Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply]
    exact h.sum cy _ fun t => hE _ _ _ _ (ih t b)
theorem CorrespondingEntries.correspondingEntries_trace_pow (cy : ∀ y, Continuous fun x => c (x, y)) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Module.End ℂ (V (πL u i) c0))}
    {Eo : Fin (n + 1) → Fin (n + 1) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)}
    (hE : ∀ a b F v, CorrespondingEntries u X c i p c0 F v → CorrespondingEntries u X c i p c0 (Eo a b F) (M a b v)) (m : ℕ) (h : CorrespondingEntries u X c i p c0 F v) :
    CorrespondingEntries u X c i p c0 (TwistedTraceFormula.S.gelfandInvariantTrace Eo m F) ((M ^ m).trace v) := by
  simp only [TwistedTraceFormula.S.gelfandInvariantTrace, Matrix.trace, Matrix.diag, LinearMap.sum_apply]
  exact h.sum cy _ fun t => h.pw cy hE m t t
theorem CorrespondingEntries.eH (cy : ∀ y, Continuous fun x => c (x, y)) (s : ℂ) (a b) (h : CorrespondingEntries u X c i p c0 F v) :
    CorrespondingEntries u X c i p c0 (TwistedTraceFormula.S.eH s (AutomorphicRepresentationsGL.jC i) a b F) ((1 / 2 : ℂ) • (LieAlgebraAction (πL u i) c0 (Matrix.single a b 1) v + s • LieAlgebraAction (πL u i) c0 (Complex.I • Matrix.single a b 1) v)) :=
  (((h.lie cy _).add cy ((h.lie cy _).smul s)).smul _)
theorem CorrespondingEntries.hol (cy : ∀ y, Continuous fun x => c (x, y)) (a b F v) (h : CorrespondingEntries u X c i p c0 F v) :
    CorrespondingEntries u X c i p c0 (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i) a b F) (holomorphicPartMatrix (A := Module.End ℂ (V (πL u i) c0)) (LieAlgebraAction (πL u i) c0) a b v) := by
  have := h.eH cy (-Complex.I) a b
  convert this using 1
  simp [holomorphicPartMatrix, sub_eq_add_neg]
  module
theorem CorrespondingEntries.anti (cy : ∀ y, Continuous fun x => c (x, y)) (a b F v) (h : CorrespondingEntries u X c i p c0 F v) :
    CorrespondingEntries u X c i p c0 (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i) a b F) (antiholomorphicPartMatrix (A := Module.End ℂ (V (πL u i) c0)) (LieAlgebraAction (πL u i) c0) a b v) := by
  have := h.eH cy Complex.I a b
  convert this using 1
  simp [antiholomorphicPartMatrix]
end rel
end ArtinGaloisProofs.WignerCasimirEigenvalue
