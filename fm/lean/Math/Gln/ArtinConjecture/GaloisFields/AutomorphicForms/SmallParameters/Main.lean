import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallParameters.FieldTransport
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SmallParameterTransport
open AutomorphicRepresentationsGL hiding WBC

theorem main (k : Type) [Field k] [NumberField k] (m : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin m)) (v : RamanujanSelberg.Pl k)
    (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) (hm : 0 < m) (hu : π.Unitary) :
    LocalLanglandsCorrespondence.SmP (AutomorphicRepresentationsGL.rec' M.pt (Fin m) (AutomorphicRepresentationsGL.Ld.pull M.c (π.loc v))) := by
  obtain ⟨k', hk', ⟨σ⟩⟩ := fld_model k
  have hov : AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ v
  obtain ⟨c, hci, -, hl⟩ := LocalCoefficients.locConj k' k σ m (trF σ π) π (AutomorphicRepresentationsGL.plE σ v) v (tr_conj σ π) hov
  have riso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (π.loc v)) ((trF σ π).loc (AutomorphicRepresentationsGL.plE σ v)) :=
    (LocalCoefficients.locF_holds k' m (trF σ π) (AutomorphicRepresentationsGL.plE σ v)).2.2.1 _ hl
  have sm := (LocalLanglandsCorrespondence.uniP_of_in CyclicBaseChange.Top.inn LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal k' ⟨⟨m, trF σ π⟩, hm⟩ (AutomorphicRepresentationsGL.plE σ v) (unit_conj σ hu)).1
  have R : LocalCorrespondence.RR := (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1
  have sm2 : LocalLanglandsCorrespondence.SmP (AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV k' (AutomorphicRepresentationsGL.plE σ v)) (Fin m) (AutomorphicRepresentationsGL.Ld.pull c (π.loc v))) := by
    rw [LocalCorrespondence.ReciprocityIsoAssembly.rec_iso R hl.1 riso]; exact sm
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨fun a => by simpa using hci.norm_map_of_map_zero (map_zero c) a, hov.residue_card_eq_of_over.symm⟩
  obtain ⟨M2, h2, hc2⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneTheory.ptV k' (AutomorphicRepresentationsGL.plE σ v)) c tp
  obtain ⟨a, ε, r, hL⟩ := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
  obtain ⟨σI, hσI⟩ := LocalCorrespondence.generic_induced_data_holds.ex (LocalCorrespondence.lf v) m (π.loc v) (LocalCoefficients.locF_holds k m π v).1.1
  have mod := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL (LocalCorrespondence.lf v)
  rw [← hσI, ← (mod M).2.2 m σI]
  refine smallParameter_model_independent _ M M2 _ ?_
  rw [(mod M2).2.2 m σI, hσI]
  cases M2
  dsimp only at h2 hc2 ⊢
  subst h2
  subst hc2
  exact sm2

end ArtinGaloisProofs.SmallParameterTransport

namespace ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness
theorem smallLoc_holds : ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.SmallLoc := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.SmallLoc
  exact fun k _ _ m π v M hm hu => ArtinGaloisProofs.SmallParameterTransport.main k m π v M hm hu
end ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness
