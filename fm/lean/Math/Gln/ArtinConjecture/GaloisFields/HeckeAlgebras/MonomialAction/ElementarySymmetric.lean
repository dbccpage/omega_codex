import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.Cardinalities
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {P : Type} {b : ℕ} {R : Type} [CommRing R]

theorem fam_iff (k : ℕ) (t : Finset (Fin (2 * b + 1))) : t ∈ Fam b k ↔
    ((t.filter fun a => a.val < b + 1).card = ((initialSegmentFinset b k).filter fun a => a.val < b + 1).card ∧
     (t.filter fun a => ¬ a.val < b + 1).card = ((initialSegmentFinset b k).filter fun a => ¬ a.val < b + 1).card) := by
  simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := filter_map_parabolicWeyl hp (initialSegmentFinset b k)
    rw [h1, h2, Finset.card_map, Finset.card_map]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact exists_parabolicWeyl_eq_map_of_card_eq _ _ h1.symm h2.symm

theorem mem_blkOne (a : Fin (2 * b + 1)) : a ∈ blkOne b ↔ a.val < b + 1 := by simp [blkOne]
theorem mem_blkTwo (a : Fin (2 * b + 1)) : a ∈ blkTwo b ↔ b + 1 ≤ a.val := by simp [blkTwo]

theorem card_blkOne : (blkOne b).card = b + 1 := card_initialSegmentFinset (b := b) (b + 1) (by omega)

theorem fam_inl (j : ℕ) (hj : j < b + 1) : Fam b (j + 1) = (blkOne b).powersetCard (j + 1) := by
  have l1 : ((initialSegmentFinset b (j + 1)).filter fun a => a.val < b + 1) = initialSegmentFinset b (j + 1) :=
    Finset.filter_true_of_mem fun a ha => by simp [initialSegmentFinset] at ha; omega
  have l2 : ((initialSegmentFinset b (j + 1)).filter fun a => ¬ a.val < b + 1) = ∅ :=
    Finset.filter_false_of_mem fun a ha => by simp [initialSegmentFinset] at ha; omega
  ext t
  rw [fam_iff, l1, l2, card_initialSegmentFinset _ (by omega), Finset.card_empty, Finset.mem_powersetCard,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : t ⊆ blkOne b := fun a ha => (mem_blkOne a).2 (not_not.1 (h2 ha))
    refine ⟨hs, ?_⟩
    rw [Finset.filter_true_of_mem fun a ha => (mem_blkOne a).1 (hs ha)] at h1
    exact h1
  · rintro ⟨hs, hc⟩
    refine ⟨?_, fun a ha => not_not.2 ((mem_blkOne a).1 (hs ha))⟩
    rw [Finset.filter_true_of_mem fun a ha => (mem_blkOne a).1 (hs ha)]
    exact hc

theorem fam_inr (j : ℕ) (hj : j < b) :
    Fam b (b + 1 + (j + 1)) = ((blkTwo b).powersetCard (j + 1)).image (fun t2 => blkOne b ∪ t2) := by
  have l1 : ((initialSegmentFinset b (b + 1 + (j + 1))).filter fun a => a.val < b + 1) = blkOne b := by
    ext a; simp [initialSegmentFinset, blkOne]; omega
  have l2 : ((initialSegmentFinset b (b + 1 + (j + 1))).filter fun a => ¬ a.val < b + 1).card = j + 1 := by
    have := Finset.card_filter_add_card_filter_not (s := initialSegmentFinset b (b + 1 + (j + 1))) (fun a => a.val < b + 1)
    rw [l1, card_blkOne, card_initialSegmentFinset _ (by omega)] at this
    omega
  ext t
  rw [fam_iff, l1, l2, card_blkOne, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨t.filter fun a => ¬ a.val < b + 1, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun a ha => ?_, h2⟩
      rw [Finset.mem_filter] at ha
      rw [mem_blkTwo]; omega
    · have e1 : (t.filter fun a => a.val < b + 1) = blkOne b := by
        refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [h1, card_blkOne])
        rw [Finset.mem_filter] at ha
        exact (mem_blkOne a).2 ha.2
      rw [← e1, Finset.filter_union_filter_not_eq]
  · rintro ⟨t2, ht2, rfl⟩
    rw [Finset.mem_powersetCard] at ht2
    have e1 : ((blkOne b ∪ t2).filter fun a => a.val < b + 1) = blkOne b := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, mem_blkOne]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨Or.inl h, h⟩
    have e2 : ((blkOne b ∪ t2).filter fun a => ¬ a.val < b + 1) = t2 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, mem_blkOne]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · intro h
        have := (mem_blkTwo a).1 (ht2.1 h)
        exact ⟨Or.inr h, by omega⟩
    rw [e1, e2, card_blkOne]
    exact ⟨rfl, ht2.2⟩

theorem heckeGeneratorPolynomial_inl (w : P) (j : ℕ) :
    (map (Int.castRingHom R) (esymmBlockVariables (blkOne b) w (j + 1)) : MvPolynomial (P × Fin (2 * b + 1)) R) =
      ∑ t ∈ (blkOne b).powersetCard (j + 1), ∏ a ∈ t, X (w, a) := by
  simp [esymmBlockVariables, map_sum, map_prod, map_X]

theorem heckeGeneratorPolynomial_inr (w : P) (j : ℕ) :
    (map (Int.castRingHom R) (esymmBlockVariables (blkOne b) w (b + 1) * esymmBlockVariables (blkTwo b) w (j + 1)) :
      MvPolynomial (P × Fin (2 * b + 1)) R) =
      ∑ t ∈ ((blkTwo b).powersetCard (j + 1)).image (fun t2 => blkOne b ∪ t2), ∏ a ∈ t, X (w, a) := by
  have hinj : Set.InjOn (fun t2 => blkOne b ∪ t2)
      (((blkTwo b).powersetCard (j + 1) : Finset (Finset (Fin (2 * b + 1)))) : Set (Finset (Fin (2 * b + 1)))) := by
    intro t1 h1 t2 h2 h
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at h1 h2
    have key : ∀ s : Finset (Fin (2 * b + 1)), s ⊆ blkTwo b →
        ((blkOne b ∪ s).filter fun a => ¬ a.val < b + 1) = s := by
      intro s hs
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, mem_blkOne]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · intro h
        have := (mem_blkTwo a).1 (hs h)
        exact ⟨Or.inr h, by omega⟩
    have := congrArg (fun s => s.filter fun a => ¬ a.val < b + 1) h
    simp only at this
    rw [key _ h1.1, key _ h2.1] at this
    exact this
  rw [Finset.sum_image hinj, map_mul]
  have hc : esymmBlockVariables (P := P) (blkOne b) w (b + 1) = ∏ a ∈ blkOne b, X (w, a) := by
    rw [esymmBlockVariables, ← card_blkOne (b := b), Finset.powersetCard_self, Finset.sum_singleton]
  rw [hc]
  simp only [esymmBlockVariables, map_sum, map_prod, map_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t2 ht2 => ?_
  rw [Finset.mem_powersetCard] at ht2
  rw [Finset.prod_union]
  rw [Finset.disjoint_left]
  intro a h1 h2
  have := (mem_blkOne a).1 h1
  have := (mem_blkTwo a).1 (ht2.1 h2)
  omega

theorem affineWeylPolynomialAction_generatorFunction [Fintype P] {T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))} (hT : IsTr T) (g : BlockGeneratorIndex P b)
    {y : MvPolynomial (P × Fin (2 * b + 1)) R} (hy : IsBlockWeylInvariant y) :
    affineWeylPolynomialAction T (affineWeylGeneratorFunction g) y = map (Int.castRingHom R) (heckeGeneratorPolynomial g) * y := by
  obtain ⟨w, j | j⟩ := g
  · show affineWeylPolynomialAction T (minusculeDoubleCosetIndicator w (j.val + 1)) y = _
    rw [gen_act hT w _ hy, fam_inl _ j.isLt]
    simp only [heckeGeneratorPolynomial]
    rw [heckeGeneratorPolynomial_inl]
  · show affineWeylPolynomialAction T (minusculeDoubleCosetIndicator w (b + 1 + (j.val + 1))) y = _
    rw [gen_act hT w _ hy, fam_inr _ j.isLt]
    simp only [heckeGeneratorPolynomial]
    rw [heckeGeneratorPolynomial_inr]

end ArtinGaloisProofs.MonomialActionDictionary
