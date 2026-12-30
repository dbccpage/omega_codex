import Gln.ForMathlib.Elimination.Specialization.ValuedFieldTransfer

open Set

namespace Size

variable {K K' ι : Type*} [Field K] [Field K'] [Fintype ι] {σ : GrowthScale} {G H : Set (K × K')}
    {s t u : ℕ}

theorem card_smallRoots_le_of_ncard_le (hσ : σ.Absorbs id) {S : Set K} (finite : S.Finite)
    (few : S.ncard ≤ σ s) :
    ∃ _ : Fintype (smallRoots (σ (s + 1)) S), Fintype.card (smallRoots (σ (s + 1)) S) ≤ σ (s + 7) :=
  have ⟨finite, count⟩ := ncard_smallRoots_le finite (hσ.le_dim_succ_of_le_size few)
  ⟨finite.fintype, (@Nat.card_eq_fintype_card _ (_)).ge.trans (hσ.le_of_le_two_pow count)⟩

variable (σ G t) in
structure SameRelationsAt : Prop where
  absorbs : σ.Absorbs id
  finite : G.Finite
  sameRelations : SameRelations (σ t) G

namespace SameRelationsAt

theorem mono (h : SameRelationsAt σ H u) (sub : G ⊆ H) (le : t ≤ u) : SameRelationsAt σ G t :=
  ⟨h.absorbs, h.finite.subset sub, h.sameRelations.mono (σ.mono le) sub⟩

theorem of_le (h : SameRelationsAt σ G u) (le : t ≤ u) : SameRelationsAt σ G t :=
  h.mono subset_rfl le

theorem swap (h : SameRelationsAt σ G t) : SameRelationsAt σ (Prod.swap '' G) t :=
  ⟨h.absorbs, h.finite.image _, h.sameRelations.swap⟩

theorem prodMap {L L' : Type*} [Field L] [Field L'] (h : SameRelationsAt σ G t) (φ : K →+* L)
    (ψ : K' →+* L') :
    SameRelationsAt σ (Prod.map φ ψ '' G) t :=
  ⟨h.absorbs, h.finite.image _, h.sameRelations.prodMap φ.injective ψ.injective⟩

theorem of_prodMap {L L' : Type*} [Field L] [Field L'] {φ : K →+* L} {ψ : K' →+* L'}
    (h : SameRelationsAt σ (Prod.map φ ψ '' G) t) : SameRelationsAt σ G t :=
  ⟨h.absorbs, h.finite.of_finite_image (φ.injective.prodMap ψ.injective).injOn,
    h.sameRelations.of_prodMap φ.injective ψ.injective⟩

theorem factorial_ne_zero (h : SameRelationsAt σ G t) {m : ℕ} (m_le : m ≤ σ s)
    (ne : (m.factorial : K) ≠ 0) (le : s + 2 ≤ t := by omega) : (m.factorial : K') ≠ 0 :=
  have small : m.factorial ≤ σ (s + 2) := σ.factorial_le (h.absorbs.le_dim_succ_of_le_size m_le)
  ((h.of_le le).sameRelations _ (natCast_mem_smallPolyValues small)).ne.1 ne

theorem exists_union_pairs [IsAlgClosed K'] (h : SameRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z : ι → K) : ∃ z', SameRelationsAt σ (G ∪ pairs z z') t := by
  let j := algebraMap K (AlgebraicClosure K)
  have closure := h.prodMap j (.id K')
  have trivial : PreservesIntegrality (σ (t + 11)) ⊤ ⊤ _ := ⟨closure.sameRelations, fun _ _ ↦ id⟩
  obtain ⟨z', alike, -⟩ := trivial.exists_union_pairs h.absorbs closure.finite card (j ∘ z)
  exact ⟨z', h.absorbs, h.finite.union (finite_range _), .of_prodMap j.injective
    (RingHom.id K').injective (by simpa only [image_union, pairs, ← range_comp] using! alike)⟩

theorem exists_union_pairs_comp_eq [IsAlgClosed K'] {κ : Type*} [Finite κ]
    (h : SameRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ t) {z : ι → K} {e : κ → ι}
    {a : κ → K'} (free : ¬ HasSmallRelation (σ (t + 11)) (Prod.fst '' G) (z <| e ·))
    (free' : ¬ HasSmallRelation (σ (t + 11)) (Prod.snd '' G) a) :
    ∃ z', (z' <| e ·) = a ∧ SameRelationsAt σ (G ∪ pairs z z') t := by
  obtain ⟨z', alike⟩ := exists_union_pairs
    ⟨h.absorbs, h.finite.union (finite_range _), h.sameRelations.union_pairs free free'⟩ card z
  exact ⟨z', funext fun j ↦
    alike.sameRelations.right_unique (.inr ⟨e j, rfl⟩) (.inl (.inr ⟨j, rfl⟩)),
    alike.mono (union_subset_union_left _ subset_union_left) le_rfl⟩

open MvPolynomial in
theorem exists_comp_eq_aeval_eq_zero_iff {L Ω κ : Type*} [Field L] [Algebra K L] [Field Ω]
    [Algebra K' Ω] [IsAlgClosed Ω] [Finite κ] (h : SameRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) {y : ι → L} {e : κ → ι}
    (free : AlgebraicIndependent K (y <| e ·)) {u : κ → Ω} (free' : AlgebraicIndependent K' u) :
    ∃ w, (w <| e ·) = u ∧ ∀ P ∈ smallPolysOver (σ t) G ι,
      aeval y (map (.fst K K') P) = 0 ↔ aeval w (map (.snd K K') P) = 0 := by
  obtain ⟨w, value, alike⟩ :=
    (h.prodMap (algebraMap K L) (algebraMap K' Ω)).exists_union_pairs_comp_eq card
      (·.not_algebraicIndependent (by rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩; simp) free)
      (·.not_algebraicIndependent (by rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩; simp) free')
  exact ⟨w, value, sameRelations_image_algebraMap_union_pairs.1 alike.sameRelations⟩

theorem exists_union_pairs_left [IsAlgClosed K] (h : SameRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z' : ι → K') : ∃ z, SameRelationsAt σ (G ∪ pairs z z') t := by
  obtain ⟨z, alike⟩ := h.swap.exists_union_pairs card z'
  exact ⟨z, by simpa [image_union, image_image, pairs, ← range_comp'] using alike.swap⟩

theorem exists_small_polynomial_of_totalDegree_le [IsAlgClosed K'] {κ : Type*} [Fintype κ]
    (h : SameRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ s) {F : κ → MvPolynomial ι K}
    (deg : ∀ j, (F j).totalDegree ≤ σ s) (few : Fintype.card κ ≤ σ s) (le : s + 9 ≤ t := by omega) :
    ∃ H ⊇ G, SameRelationsAt σ H t ∧
      ∀ j, ∃ P ∈ smallPolysOver (σ (s + 2)) H ι, P.map (RingHom.fst K K') = F j := by
  have small (j) : F j ∈ smallPolysOver (σ (s + 2)) univ ι :=
    mem_smallPolysOver_of_coeff card (deg j) fun _ ↦ mem_smallPolyValues_of_mem (mem_univ _)
  obtain ⟨T, -, short, mem⟩ := exists_finset_forall_mem_smallPolyValues h.absorbs (by small) small
  obtain ⟨c', alike : SameRelationsAt σ (G ∪ pairs ((↑) : T → K) c') t⟩ :=
    h.exists_union_pairs (by small) ((↑) : T → K)
  exact ⟨_, subset_union_left, alike, fun j ↦ (image_map_smallPolysOver (.fst K K')).ge
    (smallPolysOver_mono le_rfl (by simp [image_union]) (mem j))⟩

end SameRelationsAt

end Size
