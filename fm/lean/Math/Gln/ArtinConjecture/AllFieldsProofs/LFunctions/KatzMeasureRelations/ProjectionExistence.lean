import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ProjectionExistenceStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinAllFieldsLemmas.ClassGroupProjectionExistence

variable (K : Type) [Field K] [NumberField K]

lemma unitsOut_anti {S T : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (h : S ⊆ T) : ArtinAllFieldsProofs.Z.unitsOut K T ≤ ArtinAllFieldsProofs.Z.unitsOut K S := by
  refine Subgroup.closure_mono ?_
  intro y hy w
  refine ⟨fun hw => (hy w).1 (h hw), fun _ => ?_⟩
  by_cases hT : w ∈ T
  · rw [(hy w).1 hT, map_one]
  · exact (hy w).2 hT

lemma clKer_anti {S T : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (h : S ⊆ T) : ArtinAllFieldsProofs.Z.clKer K T ≤ ArtinAllFieldsProofs.Z.clKer K S :=
  Subgroup.topologicalClosure_mono (sup_le_sup_left (unitsOut_anti K h) _)

lemma exists_proj {S T : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (h : S ⊆ T) :
    ∃ φ : ArtinAllFieldsProofs.Z.Gal K T →ₜ* ArtinAllFieldsProofs.Z.Gal K S, ∀ y, φ (ArtinAllFieldsProofs.Z.cls K T y) = ArtinAllFieldsProofs.Z.cls K S y :=
  ⟨⟨QuotientGroup.map (ArtinAllFieldsProofs.Z.clKer K T) (ArtinAllFieldsProofs.Z.clKer K S) (MonoidHom.id _) (clKer_anti K h),
      (QuotientGroup.isQuotientMap_mk (ArtinAllFieldsProofs.Z.clKer K T)).continuous_iff.2 QuotientGroup.continuous_mk⟩,
    fun _ => rfl⟩

end ArtinAllFieldsLemmas.ClassGroupProjectionExistence

theorem ArtinAllFieldsProofs.Z.G.headProjExists_holds : ArtinAllFieldsProofs.Z.G.HeadProjExists := by
  unfold ArtinAllFieldsProofs.Z.G.HeadProjExists
  intro K _ _ S w
  exact ArtinAllFieldsLemmas.ClassGroupProjectionExistence.exists_proj K (Set.subset_insert w S)
