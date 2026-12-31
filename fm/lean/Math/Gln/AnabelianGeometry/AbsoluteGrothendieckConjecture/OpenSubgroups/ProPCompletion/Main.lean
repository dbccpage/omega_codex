import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Construction

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂

open AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def freeProPCompletionGenerator (h : ℕ) (i : Fin h) : (⊤ : Subgroup (co_F p (FreeGroup (Fin h)))) :=
  toProPCompletionTop p (FreeGroup (Fin h)) (FreeGroup.of i)

theorem co_freeSys (h : ℕ) : FreeSys p (⊤ : Subgroup (co_F p (FreeGroup (Fin h)))) h (freeProPCompletionGenerator p h) := by
  intro P _ _ hP α
  obtain ⟨t, ht, htj⟩ := co_topEx p (FreeGroup (Fin h)) hP (FreeGroup.lift α)
  have hx : ∀ i, t (freeProPCompletionGenerator p h i) = α i := fun i => by
    rw [freeProPCompletionGenerator, htj]; simp
  refine ⟨t, ⟨ht, hx⟩, fun t' ht' => ?_⟩
  refine co_topUnique p _ t' t ht'.1 ht (FreeGroup.ext_hom _ _ fun i => ?_)
  exact (ht'.2 i).trans (hx i).symm

theorem freeProPGroupExists_holds : FreeProPGroupExists p := fun h =>
  ⟨co_F p (FreeGroup (Fin h)), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, freeProPCompletionGenerator p h, proP_proPCompletion p _, co_freeSys p h⟩

def co_rel (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod

abbrev co_Pi (g : ℕ) : Type := PresentedGroup ({co_rel g} : Set (FreeGroup (Fin g ⊕ Fin g)))

def freeGroupToSurfaceCompletion (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* (⊤ : Subgroup (co_F p (co_Pi g))) :=
  (toProPCompletionTop p (co_Pi g)).comp (PresentedGroup.mk _)

def co_a (g : ℕ) (i : Fin g) : (⊤ : Subgroup (co_F p (co_Pi g))) :=
  freeGroupToSurfaceCompletion p g (FreeGroup.of (Sum.inl i))

def co_b (g : ℕ) (i : Fin g) : (⊤ : Subgroup (co_F p (co_Pi g))) :=
  freeGroupToSurfaceCompletion p g (FreeGroup.of (Sum.inr i))

theorem co_relMap {G : Type} [Group G] (g : ℕ) (φ : FreeGroup (Fin g ⊕ Fin g) →* G) :
    φ (co_rel g) = (List.ofFn fun i => φ (FreeGroup.of (Sum.inl i)) * φ (FreeGroup.of (Sum.inr i)) *
      (φ (FreeGroup.of (Sum.inl i)))⁻¹ * (φ (FreeGroup.of (Sum.inr i)))⁻¹).prod := by
  rw [co_rel, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

theorem co_surfSys (g : ℕ) (hg : 2 ≤ g) :
    SurfSys p (⊤ : Subgroup (co_F p (co_Pi g))) g (co_a p g) (co_b p g) := by
  refine ⟨hg, ?_, ?_⟩
  · have h1 : freeGroupToSurfaceCompletion p g (co_rel g) = 1 := by
      show toProPCompletionTop p (co_Pi g) (PresentedGroup.mk _ (co_rel g)) = 1
      rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    rw [co_relMap] at h1
    exact h1
  · intro P _ _ hP α β hαβ
    have hr : ∀ r ∈ ({co_rel g} : Set (FreeGroup (Fin g ⊕ Fin g))),
        FreeGroup.lift (Sum.elim α β) r = 1 := by
      rintro r rfl
      rw [co_relMap]
      simpa using hαβ
    obtain ⟨t, ht, htj⟩ := co_topEx p (co_Pi g) hP (PresentedGroup.toGroup hr)
    have ha : ∀ i, t (co_a p g i) = α i := fun i => by
      show t (toProPCompletionTop p (co_Pi g) (PresentedGroup.of (Sum.inl i))) = α i
      rw [htj, PresentedGroup.toGroup.of]; rfl
    have hb : ∀ i, t (co_b p g i) = β i := fun i => by
      show t (toProPCompletionTop p (co_Pi g) (PresentedGroup.of (Sum.inr i))) = β i
      rw [htj, PresentedGroup.toGroup.of]; rfl
    refine ⟨t, ⟨ht, ha, hb⟩, fun t' ht' => ?_⟩
    refine co_topUnique p _ t' t ht'.1 ht (PresentedGroup.ext fun x => ?_)
    rcases x with i | i
    · exact (ht'.2.1 i).trans (ha i).symm
    · exact (ht'.2.2 i).trans (hb i).symm

theorem co_exS : SurfaceProPGroupExists p := fun g hg =>
  ⟨co_F p (co_Pi g), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, co_a p g, co_b p g, proP_proPCompletion p _, co_surfSys p g hg⟩

end

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂
