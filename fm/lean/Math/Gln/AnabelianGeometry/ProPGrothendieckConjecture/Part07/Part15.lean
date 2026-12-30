import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part17

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

def ZP' : Prop := ∀ (K : Type) [Field K] [CharZero K],
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    ∃ F : Subfield K, (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) ∧ auxiliaryFieldProperty F ∧ Module.Finite F K

example : ZP' ↔ InertiaAuxProperty := by
  simp only [ZP', auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia]
  exact ⟨fun h K _ _ a => (h K a).imp fun _ b => ⟨b.2.2, b.1, b.2.1⟩,
    fun h K _ _ a => (h K a).imp fun _ b => ⟨b.2.1, b.2.2, b.1⟩⟩

theorem mem_subfield_of_closure_generators_mem {K : Type} [Field K] (T : Set K) (S : Subfield (Subfield.closure T))
    (h : ∀ x : Subfield.closure T, x.1 ∈ T → x ∈ S) (x : Subfield.closure T) : x ∈ S := by
  have : Subfield.closure T ≤ S.map (Subfield.closure T).subtype :=
    Subfield.closure_le.2 fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, h _ hy, rfl⟩
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem isFinitelyGeneratedField_subfieldClosure {K : Type} [Field K] (T : Finset K) : IsFinitelyGeneratedField (Subfield.closure (T : Set K)) :=
  ⟨T.preimage Subtype.val Subtype.val_injective.injOn, eq_top_iff.2 fun x _ =>
    mem_subfield_of_closure_generators_mem _ _ (fun _ hy => Subfield.subset_closure (Finset.mem_preimage.2 hy)) x⟩

theorem characterFiniteOfFiniteOnInertia_of_simple_generation (hT : CharacterVanishingAuxiliary) {K : Type} [Field K] [CharZero K] (F E : Subfield K) (hle : F ≤ E) (x : E)
    (hF : IsFinitelyGeneratedField F) (hx : Transcendental F x.1)
    (H : ∀ S : Subfield E, (∀ y : E, y.1 ∈ F → y ∈ S) → x ∈ S → ∀ y, y ∈ S) (h : CharacterFiniteOfFiniteOnInertia F) : CharacterFiniteOfFiniteOnInertia E := by
  let := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine hT F E x hF ((transcendental_algebraMap_iff (A := K) Subtype.val_injective).1 hx) ?_ h
  exact eq_top_iff.2 fun y _ => H F⟮x⟯.toSubfield
    (fun z hz => F⟮x⟯.algebraMap_mem ⟨z.1, hz⟩) (mem_adjoin_simple_self F x) y

theorem characterFiniteOfFiniteOnInertia_closure_insert (hT : CharacterVanishingAuxiliary) {K : Type} [Field K] [CharZero K] (T : Finset K) (x : K)
    (hx : Transcendental (Subfield.closure (T : Set K)) x) (h : CharacterFiniteOfFiniteOnInertia (Subfield.closure (T : Set K))) :
    CharacterFiniteOfFiniteOnInertia (Subfield.closure (insert x (T : Set K))) := by
  refine characterFiniteOfFiniteOnInertia_of_simple_generation hT _ _ (Subfield.closure_mono (Set.subset_insert _ _))
    ⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩ (isFinitelyGeneratedField_subfieldClosure T) hx (fun S h1 h2 => mem_subfield_of_closure_generators_mem _ S ?_) h
  rintro z (h3 | h3)
  · rwa [show z = ⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩ from Subtype.ext h3]
  · exact h1 z (Subfield.subset_closure h3)

theorem exists_finset_characterFinite_and_isIntegral (hQ : CharacterFinitenessAuxiliary) (hT : CharacterVanishingAuxiliary) {K : Type} [Field K] [CharZero K] (s : Finset K) :
    ∃ T : Finset K, CharacterFiniteOfFiniteOnInertia (Subfield.closure (T : Set K)) ∧
      ∀ x ∈ s, IsIntegral (Subfield.closure (T : Set K)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, by simp⟩
    rw [Finset.coe_empty, Subfield.closure_empty, Subfield.bot_eq_of_charZero]
    exact characterFiniteOfFiniteOnInertia_of_ringEquiv (algebraMap ℚ K).rangeRestrictFieldEquiv hQ
  | insert x s _ ih =>
    obtain ⟨T, h1, h2⟩ := ih
    by_cases hx : IsAlgebraic (Subfield.closure (T : Set K)) x
    · exact ⟨T, h1, Finset.forall_mem_insert _ _ _ |>.2 ⟨hx.isIntegral, h2⟩⟩
    · refine ⟨insert x T, ?_⟩
      rw [Finset.coe_insert]
      refine ⟨characterFiniteOfFiniteOnInertia_closure_insert hT T x hx h1, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun y hy => ?_⟩⟩
      · exact isIntegral_algebraMap (x := (⟨x, Subfield.subset_closure (Set.mem_insert _ _)⟩ :
          Subfield.closure (insert x (T : Set K))))
      · exact IsIntegral.map_of_comp_eq
          (Subfield.inclusion (Subfield.closure_mono (Set.subset_insert _ _))) (RingHom.id K) rfl
          (h2 y hy)

theorem zp : CharacterFinitenessAuxiliary → CharacterVanishingAuxiliary → InertiaAuxProperty := by
  intro hQ hT K _ _ ⟨s, hs⟩
  obtain ⟨T, h1, h2⟩ := exists_finset_characterFinite_and_isIntegral hQ hT s
  refine ⟨_, ?_, isFinitelyGeneratedField_subfieldClosure T, h1⟩
  have h3 := finiteDimensional_adjoin (S := (s : Set K)) h2
  have h4 : adjoin (Subfield.closure (T : Set K)) (s : Set K) = ⊤ := eq_top_iff.2 fun x _ =>
    (Subfield.closure_le (t := (adjoin (Subfield.closure (T : Set K)) (s : Set K)).toSubfield)).2
      (subset_adjoin _ _)
      (hs.ge (Subfield.mem_top x))
  rw [h4] at h3
  exact topEquiv.toLinearEquiv.finiteDimensional

end FinitelyGeneratedFields
end ProPGrothendieck
