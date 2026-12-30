import Gln.AlgebraicGeometry.BlowUps.BlowupCharts

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace BlowUps

variable {W W' W'' : Scheme.{u}}

def off (U : W.Opens) (S : Set W) (hS : IsClosed S) : W.Opens := ⟨(U : Set W) \ S, U.2.sdiff hS⟩

def preimageComplementClosed (c : W' ⟶ W) (V : W.Opens) : Closeds W' :=
  ⟨(⇑c) ⁻¹' (V : Set W)ᶜ, V.2.isClosed_compl.preimage c.continuous⟩

lemma coe_off (U : W.Opens) (S : Set W) (hS : IsClosed S) : (off U S hS : Set W) = (U : Set W) \ S := rfl

lemma coe_boundaryLocus (c : W' ⟶ W) (V : W.Opens) : (preimageComplementClosed c V : Set W') = (⇑c) ⁻¹' (V : Set W)ᶜ := rfl

lemma off_le (U : W.Opens) (S : Set W) (hS : IsClosed S) : off U S hS ≤ U := fun _ h => h.1

lemma not_mem_boundaryLocus_iff {c : W' ⟶ W} {V : W.Opens} {p : W'} : p ∉ preimageComplementClosed c V ↔ c p ∈ V := not_not

lemma compl_boundaryLocus (c : W' ⟶ W) (V : W.Opens) : (preimageComplementClosed c V : Set W')ᶜ = (⇑c) ⁻¹' (V : Set W) := by
  rw [coe_boundaryLocus, Set.preimage_compl, compl_compl]

lemma preimage_subset_boundaryLocus_off (c : W' ⟶ W) (U : W.Opens) (S : Set W) (hS : IsClosed S) :
    (⇑c) ⁻¹' S ⊆ preimageComplementClosed c (off U S hS) := fun _ h h' => h'.2 h

lemma off_nonempty [IsIntegral W] {U : W.Opens} (hU : (U : Set W).Nonempty) {S : Set W}
    (hS : IsClosed S) (h : S ≠ Set.univ) : (off U S hS : Set W).Nonempty :=
  nonempty_preirreducible_inter U.2 hS.isOpen_compl hU (Set.nonempty_compl.2 h)

lemma iso_of_le (c : W' ⟶ W) {U V : W.Opens} (h : V ≤ U) [IsIso (c ∣_ U)] : IsIso (c ∣_ V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]
  rw [← e]
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict c U (U.ι ⁻¹ᵁ V))).1 (inferInstanceAs (IsIso _))

lemma dense_pre [IsIntegral W'] (c : W' ⟶ W) {V : W.Opens} (hV : (V : Set W).Nonempty)
    [IsIso (c ∣_ V)] : Dense ((⇑c) ⁻¹' (V : Set W)) := by
  obtain ⟨v, hv⟩ := hV
  let p := inv (c ∣_ V) (⟨v, hv⟩ : V)
  exact (c ⁻¹ᵁ V).2.dense ⟨p.1, p.2⟩

lemma interior_boundaryLocus_eq_empty [IsIntegral W'] (c : W' ⟶ W) {V : W.Opens} (hV : (V : Set W).Nonempty)
    [IsIso (c ∣_ V)] : interior (preimageComplementClosed c V : Set W') = ∅ := by
  rw [interior_eq_empty_iff_dense_compl, compl_boundaryLocus]
  exact dense_pre c hV

lemma iso_stalk (c : W' ⟶ W) {V : W.Opens} [IsIso (c ∣_ V)] {p : W'} (hp : c p ∈ V) :
    IsIso (c.stalkMap p) := by
  have H : ∀ x : (c ⁻¹ᵁ V).toScheme, IsIso ((c ∣_ V).stalkMap x) := fun x => inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictStalkMap c V ⟨p, hp⟩)).1 (H _)

lemma regular_off (c : W' ⟶ W) {V : W.Opens} [IsIso (c ∣_ V)] {p : W'} (hp : c p ∈ V)
    (h : IsRegularLocalRing (W.presheaf.stalk (c p))) : IsRegularLocalRing (W'.presheaf.stalk p) := by
  have := iso_stalk c hp
  exact IsRegularLocalRing.of_ringEquiv (asIso (c.stalkMap p)).commRingCatIsoToRingEquiv

lemma iso_comp (τ : W'' ⟶ W') (c : W' ⟶ W) {V : W.Opens} [IsIso (c ∣_ V)] {U' : W'.Opens}
    [IsIso (τ ∣_ U')] (h : (preimageComplementClosed c V : Set W')ᶜ ⊆ U') : IsIso ((τ ≫ c) ∣_ V) := by
  have : IsIso (τ ∣_ (c ⁻¹ᵁ V)) := iso_of_le τ (U := U') fun p hp => h (not_mem_boundaryLocus_iff.2 hp)
  rw [morphismRestrict_comp]
  exact inferInstanceAs (IsIso (τ ∣_ (c ⁻¹ᵁ V) ≫ c ∣_ V))

theorem boundary_locus_properties [IsIntegral W] [IsIntegral W'] (c : W' ⟶ W) {U : W.Opens}
    (hU : (U : Set W).Nonempty) [IsIso (c ∣_ U)] {S : Set W} (hS : IsClosed S) (h : S ≠ Set.univ) :
    (off U S hS : Set W).Nonempty ∧ IsIso (c ∣_ off U S hS) ∧
      interior (preimageComplementClosed c (off U S hS) : Set W') = ∅ ∧
      ((∀ w ∈ off U S hS, IsRegularLocalRing (W.presheaf.stalk w)) →
        ∀ p : W', p ∉ preimageComplementClosed c (off U S hS) → IsRegularLocalRing (W'.presheaf.stalk p)) ∧
      ∀ (W'' : Scheme.{u}) [IsIntegral W''] (τ : W'' ⟶ W') (U' : W'.Opens), IsIso (τ ∣_ U') →
        (preimageComplementClosed c (off U S hS) : Set W')ᶜ ⊆ U' →
        IsIso ((τ ≫ c) ∣_ off U S hS) ∧ Dense ((⇑(τ ≫ c)) ⁻¹' (off U S hS : Set W)) := by
  have hV := off_nonempty hU hS h
  have hi := iso_of_le c (off_le U S hS)
  refine ⟨hV, hi, interior_boundaryLocus_eq_empty c hV, fun H p hp => regular_off c (not_mem_boundaryLocus_iff.1 hp)
    (H _ (not_mem_boundaryLocus_iff.1 hp)), fun W'' _ τ U' _ hU' => ?_⟩
  have := iso_comp τ c hU'
  exact ⟨this, dense_pre _ hV⟩

end BlowUps
