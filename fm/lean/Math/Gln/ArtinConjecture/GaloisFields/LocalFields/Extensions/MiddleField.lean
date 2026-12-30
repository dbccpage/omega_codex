import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.Core
set_option autoImplicit false
open NumberField

theorem ArtinGalois.CharacterRestrictionTraces.extMid_holds : ArtinGalois.CharacterRestrictionTraces.ExtMid := by
  unfold ArtinGalois.CharacterRestrictionTraces.ExtMid
  intro F E K _ _ _ _ _ _ _ _ _ _ v u w hu hw e he
  have hS : LocalCorrespondence.LocalDataNonempty := LocalCorrespondence.Fin1.san LocalCorrespondence.dic
  obtain ⟨g0, hg0⟩ := ArtinGaloisProofs.WeilDeligneProjectionFormula.ext_at hS u v hu
  obtain ⟨e2, he2⟩ := ArtinGaloisProofs.WeilDeligneProjectionFormula.ext_at hS w u hw
  have hf : ∀ a, e2.f (g0.f a) = e.f a := fun a => congrFun (ArtinGaloisProofs.e_deg.eq_on
    (f := fun a => e2.f (g0.f a)) (e2.cont.comp g0.cont) e.cont fun b => by
      show e2.f (g0.f _) = _
      rw [hg0 b, he2, he b, IsScalarTower.algebraMap_apply F E K b]) a
  refine ⟨{ f := g0.f, cont := g0.cont, b := e.b.trans e2.b.symm, comm := fun a => e2.b.injective ?_ }, e2, hg0, he2,
    fun z => ?_⟩
  · rw [e2.comm, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, e.comm, hf]
  · show e.b z = e2.b (e2.b.symm (e.b z))
    rw [RingEquiv.apply_symm_apply]
