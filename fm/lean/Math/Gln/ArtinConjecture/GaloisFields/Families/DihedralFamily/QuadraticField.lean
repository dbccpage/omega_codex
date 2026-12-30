import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.IntegralExtension
set_option autoImplicit false
set_option linter.style.haveILetI false
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
noncomputable section

theorem ArtinGalois.Fam.HeckePolysInterpolate.dihedralSplittingFieldDatum_holds : ArtinGalois.Fam.HeckePolysInterpolate.DihedralSplittingFieldDatum := by
  unfold ArtinGalois.Fam.HeckePolysInterpolate.DihedralSplittingFieldDatum
  intro B D A _ _
  haveI := ArtinGaloisProofs.DescentQuadraticField.nf_K2 A
  have hle := ArtinGaloisProofs.DescentQuadraticField.K_le A
  have hkF := HeckePolysInterpolate.kF_le D
  have hr : Reach D.K (ArtinGaloisProofs.DescentQuadraticField.K2 A) := Relation.ReflTransGen.single ⟨2, ArtinGaloisProofs.DescentQuadraticField.cyc_K2 A⟩
  refine ⟨ArtinGaloisProofs.DescentQuadraticField.K2 A, inferInstance, hkF.trans hle, ArtinGaloisProofs.DescentQuadraticField.lies D _ _ hkF (hkF.trans hle) hr,
    ArtinGaloisProofs.DescentQuadraticField.gal_K2 A, ArtinGaloisProofs.DescentQuadraticField.mid_K2 A, ArtinGaloisProofs.DescentQuadraticField.mid_K A, hr,
    fun g hg => ArtinGaloisProofs.DescentQuadraticField.gal_stable A hg, A.gal,
    fun v' v ho hv => (ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho).symm ▸ hv,
    fun c s => ArtinGaloisProofs.DescentQuadraticField.lies_sm_apply D _ _ hkF (hkF.trans hle) hr c s,
    fun w P f hl hf => ArtinGaloisProofs.DescentQuadraticField.frob_K2 A w P f hl hf⟩

theorem ArtinGalois.Fam.HeckePolysInterpolate.pAlg_holds : ArtinGalois.Fam.HeckePolysInterpolate.FiniteDomainMapAndCompositum := by
  unfold ArtinGalois.Fam.HeckePolysInterpolate.FiniteDomainMapAndCompositum
  refine ⟨?_, ?_⟩
  · intro S T1 T2 _ _ _ _ _ _ _ f hi hfin hint hf
    exact ArtinGaloisProofs.DescentQuadraticField.alg_map S T1 T2 f hi hfin hint hf
  · intro T1 T2 I _ _ _ _ _ _ f α hf hfin hα
    exact ArtinGaloisProofs.DescentQuadraticField.alg_join T1 T2 I f α hf hfin hα
