import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.LocalMeasures
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical SimpleTraceFormula
noncomputable section
namespace ArtinGaloisProofs.GlobalFubiniFactorization
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [-instance] ArtinGalois.AdelicMeasuresSpectralDensities.instMeasurableSpaceGT

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

instance lgH : SimpleTraceFormula.LG (RamanujanSelberg.G k N) :=
  { toLocallyCompactSpace := ArtinGaloisProofs.a12_unimod.lcG, toSecondCountableTopology := ArtinGaloisProofs.a12_unimod.scG }

theorem cpt_e0 (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N) : cpt w y = SimpleTraceFormula.cp w (RamanujanSelberg.AdelicModelIsomorphism.e y).2 := by
  rw [(RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (K := k) (n := N) y).2.2]
  exact Units.ext (Matrix.ext fun i j => rfl)

theorem infiniteComponent_eq_complexComponent (w : InfinitePlace k) (y : RamanujanSelberg.G k N) :
    ArtinGalois.SliceCentralCharacter.cI w y = ((RamanujanSelberg.AdelicModelIsomorphism.e y).1.2 ⟨w, IsTotallyComplex.isComplex w⟩).val := by
  rw [(RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (K := k) (n := N) y).2.1 ⟨w, IsTotallyComplex.isComplex w⟩]
  rfl

def prodE {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (e : B ≃ₜ* C × D) : A × B ≃ₜ* (A × C) × D :=
  { toFun := fun g => ((g.1, (e g.2).1), (e g.2).2)
    invFun := fun x => (x.1.1, e.symm (x.1.2, x.2))
    left_inv := fun g => Prod.ext rfl (e.symm_apply_apply g.2)
    right_inv := fun x => by simp
    map_mul' := fun a b => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

def eT (v : (places k).V) : RamanujanSelberg.G k N ≃ₜ* (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1 :=
  (RamanujanSelberg.AdelicModelIsomorphism.e : RamanujanSelberg.G k N ≃ₜ* SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.GF k N).trans (prodE (SimpleTraceFormula.Soft.finiteAdelicGLSplitting (T v)))

theorem eT_symm (v : (places k).V) (z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1) :
    (eT v).symm z = RamanujanSelberg.AdelicModelIsomorphism.e.symm (z.1.1, z.1.2.1 * SimpleTraceFormula.Soft.ins (T v) z.2) := rfl

theorem cpt_eT (v : (places k).V) (z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1)
    (w : RamanujanSelberg.Pl k) : cpt w ((eT v).symm z) = SimpleTraceFormula.cp w z.1.2.1 * SimpleTraceFormula.cp w (SimpleTraceFormula.Soft.ins (T v) z.2) := by
  rw [eT_symm, cpt_e0]
  simp

theorem infiniteComponent_splittingEquiv_symm (v : (places k).V) (z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1)
    (w : InfinitePlace k) : ArtinGalois.SliceCentralCharacter.cI w ((eT v).symm z) = (z.1.1.2 ⟨w, IsTotallyComplex.isComplex w⟩).val := by
  rw [eT_symm, infiniteComponent_eq_complexComponent]
  simp

theorem cpt_eT_in (v : (places k).V) (z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1)
    (w : RamanujanSelberg.Pl k) (hw : w ∈ T v) : cpt w ((eT v).symm z) = z.2 ⟨w, hw⟩ := by
  rw [cpt_eT, (SimpleTraceFormula.Soft.mem_glAwayFromS_iff_component (T v)).1 z.1.2.2 w hw, one_mul, SimpleTraceFormula.Soft.cp_ins_of_mem (T v) z.2 ⟨w, hw⟩]

theorem cpt_eT_out (v : (places k).V) (z : (SimpleTraceFormula.ArchimedeanGL₄ k N × SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ N (T v)) × ∀ w : T v, AutomorphicComparison.GLv (Fin N) w.1)
    (w : RamanujanSelberg.Pl k) (hw : w ∉ T v) : cpt w ((eT v).symm z) = SimpleTraceFormula.cp w z.1.2.1 := by
  rw [cpt_eT, SimpleTraceFormula.Soft.cp_ins_of_not_mem (T v) z.2 hw, mul_one]

def IsIndependentOfPlaces (S : Finset (RamanujanSelberg.Pl k)) (Ψ : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∀ y y' : RamanujanSelberg.G k N, (∀ w ∉ S, cpt w y = cpt w y') → (∀ w, ArtinGalois.SliceCentralCharacter.cI w y = ArtinGalois.SliceCentralCharacter.cI w y') → Ψ y = Ψ y'

def integralAtPlacesIndicator (S : Finset (RamanujanSelberg.Pl k)) (y : RamanujanSelberg.G k N) : ℂ := if ∀ w ∈ S, cpt w y ∈ RamanujanSelberg.KO w N then 1 else 0

end ArtinGaloisProofs.GlobalFubiniFactorization
