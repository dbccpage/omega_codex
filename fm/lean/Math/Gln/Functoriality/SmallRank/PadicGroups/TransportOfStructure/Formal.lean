import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso)
variable {x y z : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]
def pR (f : y.K →+* x.K) (ρ : Rp (GLv ι x.v)) : Rp (GLv ι y.v) := ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map f)⟩
theorem pull_def (f : y.K →+* x.K) (a : Cl x) : pull f a = cl (pR f a.out.2) := rfl
theorem pullRep_iso_of_iso (f : y.K →+* x.K) {ρ ρ' : Rp (GLv ι x.v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep (pR f ρ) (pR f ρ') :=
  let ⟨e, he⟩ := h; ⟨e, fun _ y => he _ y⟩
theorem pullRep_reindex_iso (f : y.K →+* x.K) {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (pR f (reidx e ρ)) (reidx e (pR f ρ)) :=
  ⟨LinearEquiv.refl ℂ _, fun g u => rfl⟩
theorem pull_cl (f : y.K →+* x.K) (ρ : Rp (GLv ι x.v)) : pull f (cl ρ) = cl (pR f ρ) := by
  rw [pull_def]
  obtain ⟨e, he⟩ := cl_eq.1 (cl_out (cl ρ))
  exact cl_eq.2 ⟨e, tr (sy (pullRep_reindex_iso f e _)) (pullRep_iso_of_iso f he)⟩
theorem pull_pull (g : y.K →+* x.K) (f : z.K →+* y.K) (a : Cl x) : pull f (pull g a) = pull (g.comp f) a := by
  rw [pull_def g, pull_cl, pull_def]
  exact cl_eq.2 ⟨Equiv.refl _, tr (reidx_perm_iso _ _) ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩
theorem pull_id (a : Cl x) : pull (RingHom.id x.K) a = a := by
  rw [pull_def]
  refine Eq.trans ?_ (cl_out a)
  exact cl_eq.2 ⟨Equiv.refl _, tr (reidx_perm_iso _ _) ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩
theorem pull_symm (e : y.K ≃+* x.K) (a : Cl x) : pull e.symm.toRingHom (pull e.toRingHom a) = a := by
  rw [pull_pull, show e.toRingHom.comp e.symm.toRingHom = RingHom.id x.K from RingHom.ext fun b => e.apply_symm_apply b,
    pull_id]
theorem pull_symm' (e : y.K ≃+* x.K) (a : Cl y) : pull e.toRingHom (pull e.symm.toRingHom a) = a := by
  simpa using pull_symm e.symm a
theorem pull_inj (e : y.K ≃+* x.K) : Function.Injective (pull e.toRingHom : Cl x → Cl y) :=
  Function.LeftInverse.injective (pull_symm e)
end BaseChangeAndInduction
