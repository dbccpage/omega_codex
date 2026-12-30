import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.FrobeniusAndInertia
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinSoluble ArtinSoluble.Z

namespace ArtinAllFieldsLemmas.ModulusInsert

theorem isFinPl_primeOf (G : Subgroup GQ) (v : QPlace) : IsFinitePlaceSet G (primeOf G v) := by
  refine ⟨?_, ?_⟩
  · rintro g hg w ⟨a, ha, rfl⟩
    exact ⟨g * a, mul_mem hg ha, mul_smul g a v⟩
  · refine (Set.finite_singleton v.char).subset ?_
    rintro _ ⟨w, ⟨g, _, rfl⟩, rfl⟩
    exact QPlace.char_smul g v

theorem isFinPl_union {G : Subgroup GQ} {S T : Set QPlace} (hS : IsFinitePlaceSet G S) (hT : IsFinitePlaceSet G T) :
    IsFinitePlaceSet G (S ∪ T) := by
  refine ⟨fun g hg w hw => ?_, ?_⟩
  · exact hw.imp (hS.stable g hg w) (hT.stable g hg w)
  · rw [Set.image_union]
    exact hS.finite.union hT.finite

end ArtinAllFieldsLemmas.ModulusInsert

theorem ArtinAllFieldsProofs.Z.G.headModulusInsertAll_holds : ArtinAllFieldsProofs.Z.G.HeadModulusInsertAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadModulusInsertAll ArtinAllFieldsProofs.Z.G.HeadModulusInsert
  intro p _ B G S v hM _
  exact
    { finS := ArtinAllFieldsLemmas.ModulusInsert.isFinPl_union hM.finS
        (ArtinAllFieldsLemmas.ModulusInsert.isFinPl_primeOf G v)
      finT := hM.finT
      P_sub := hM.P_sub
      sub := hM.sub.trans Set.subset_union_left
      ConjugatePlaces_subset := hM.ConjugatePlaces_subset.trans (Set.sdiff_subset_sdiff_left Set.subset_union_left) }
