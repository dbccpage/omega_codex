import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.Pairing
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.RightTranslationAdjoint
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
open ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem heckeAdjointTransfer_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HeckeAdjointTransfer := by
  intro hIn Q _ Uw S A M i hr hh T c hc y hy
  have ol : LocallySymmetricDeRham.OpenLev (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := Q.K) (n := M.n) M.L) :=
    (ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds Q.K M.n M.l M.u M.L M.S0 M.hLev).1
  have cf : Continuous (hr y) := by
    refine continuous_pi fun p => ?_
    obtain ⟨φ, -, e⟩ := hh.rep y p
    have h := φ.2.1.comp M.u.d.g.e.symm.continuous
    refine h.congr fun x => ?_
    exact (e _).trans (congrArg (fun z => hr y z p) (M.u.d.g.e.apply_symm_apply x))
  have iF : ∀ γ ∈ LocallySymmetricDeRham.latticeImage M.u.d.g, ∀ x, hr y (γ * x) = hr y x := by
    rintro _ ⟨γ, hγ, rfl⟩ x
    funext p
    obtain ⟨φ, -, e⟩ := hh.rep y p
    have h := φ.2.2.1 γ hγ (M.u.d.g.e.symm x)
    rw [e, e, map_mul, ContinuousMulEquiv.apply_symm_apply] at h
    exact h
  have cc : Continuous c := ArtinGaloisProofs.HeckeAdjointTranslation.cont_lev ol (fun z => (hc.1.2 z).cont) hc.1.1.lev
  exact (ArtinGaloisProofs.HeckeAdjointTranslation.adj M.u.d.g cc cf hc.1.1.inv iF hc.2.2.2 T).2.2
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
