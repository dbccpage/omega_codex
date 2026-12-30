import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.EisensteinLadder.Sds
open ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {w : Place p}

theorem locDeg_pos (F : Fld E) (w : Place p) : 0 < w.locDeg F.G := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := F.G.subgroupOf w.D))

theorem locDeg_prime : (F.prime w).place.locDeg F.G = w.locDeg F.G := by rw [← F.mover_smul, locDeg_smul_of_mem (F.mover_mem w)]

theorem degOn_P (F : Fld E) : F.degOn E.P = F.d := by
  obtain ⟨s, hs, e⟩ := exists_degOn_eq (F := F) (E.isPrimeSet_P F.le)
  rw [e, ← Finset.sum_coe_sort]
  exact E.sum_locDeg F.le (v := fun v : s => v.1.place) ⟨fun v => (hs _).1 (by simp),
    fun w hw => ⟨⟨_, (hs w).2 hw⟩, F.prime_eq_iff.1 (F.prime_place _).symm⟩,
    fun i j g hg e => Subtype.ext (by simpa only [F.prime_smul hg, prime_place] using congrArg F.prime e)⟩

theorem degOn_Pbar_eq_d (F : Fld E) : F.degOn E.ConjugatePlaces = F.d := E.star_P ▸ degOn_P F.star

theorem locDeg_le_d (hw : w ∈ pPlaces p) : w.locDeg F.G ≤ F.d := by
  have key {X} (h : IsPrimeSet F.G X) (hw : w ∈ X) : w.locDeg F.G ≤ F.degOn X := by
    obtain ⟨s, hs, e⟩ := exists_degOn_eq h
    rw [e, ← locDeg_prime]
    exact Finset.single_le_sum (f := fun v : F.Prime => v.place.locDeg F.G) (by simp) ((hs w).2 hw)
  by_cases h : w ∈ E.P
  exacts [(key (E.isPrimeSet_P F.le) h).trans (degOn_P F).le, (key (E.isPrimeSet_conjugatePlaces F.le) ⟨hw, h⟩).trans (degOn_Pbar_eq_d F).le]

theorem exists_isBase {N : ℕ} (le : F' ≤ F) (f1 : F'.F1) (sp : ∀ w ∈ pPlaces p, w.Split F.G F'.G) (hm : 25 ≤ F'.G.relIndex F.G)
    (big : ∀ w ∈ pPlaces p, 100 * N ^ 4 ≤ w.locDeg F.G) : ∃ A, F'.IsBase N A := by
  have deg (w : Place p) (hw : w ∈ pPlaces p) : w.locDeg F'.G = w.locDeg F.G := by
    rw [locDeg_of_le le, Subgroup.relIndex_eq_one.2 (sp w hw), one_mul]
  have sum {v : F.Prime} (hv : v.place ∈ pPlaces p) {Y : Finset F'.Prime} (h : ∀ u ∈ Y, F.prime u.place = v) :
      ∑ u ∈ Y, u.place.locDeg F'.G = Y.card * v.place.locDeg F.G := Finset.sum_const_nat fun u hu => by
    obtain rfl := h u hu
    rw [locDeg_prime, deg _ (by simpa [← F.mover_smul] using hv)]
  have half (v : F.Prime) (hv : v.place ∈ pPlaces p) : ∃ Y : Finset F'.Prime, Y.card = F'.G.relIndex F.G / 2 ∧ ∀ u ∈ Y, F.prime u.place = v := by
    have hB := v.place.isPrimeSet_prime F.G
    obtain ⟨s, hs, e⟩ := exists_degOn_eq hB
    obtain ⟨t, ht, e'⟩ := exists_degOn_eq (F := F') (hB.mono le)
    have ov (u) (hu : u ∈ t) : F.prime u.place = v := (F.prime_eq_iff.2 ((ht u.place).1 (by simpa))).trans (F.prime_place v)
    rw [degOn_of_le le hB, e, sum hv ov] at e'
    obtain ⟨Y, sub, c⟩ := t.exists_subset_card_eq ((Nat.div_le_self (F'.G.relIndex F.G) 2).trans (Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun v : F.Prime => v.place.locDeg F.G) (by simp)
        (by simpa using (hs _).2 (Place.mem_prime_self _ _) : v ∈ s))).trans e'.le) (locDeg_pos _ _)))
    exact ⟨Y, c, fun u hu => ov u (sub hu)⟩
  choose! Y card ov using half
  let A := {w ∈ pPlaces p | F'.prime w ∈ Y (F.prime w)}
  have st : IsStable F'.G A := fun g hg w hw => ⟨Place.smul_mem_pPlaces.2 hw.1, by rw [F'.prime_smul hg, F.prime_smul (le hg)]; exact hw.2⟩
  have key {X} (h : IsPrimeSet F.G X) (sub : X ⊆ pPlaces p) : F'.degOn (A ∩ X) = F'.G.relIndex F.G / 2 * F.degOn X := by
    obtain ⟨s, hs, e⟩ := exists_degOn_eq h
    obtain ⟨t, ht, e'⟩ := exists_degOn_eq (F := F') (B := A ∩ X)
      ⟨fun g hg w hw => ⟨st g hg w hw.1, h.1 g (le hg) w hw.2⟩, h.2.subset (Set.image_mono Set.inter_subset_right)⟩
    replace ht (u) : u ∈ t ↔ u ∈ Y (F.prime u.place) ∧ F.prime u.place ∈ s := by
      have a := ht u.place; have b := @sub u.place
      simp only [prime_place, A, Set.mem_inter_iff, Set.mem_setOf_eq] at a
      rw [a, hs]
      exact and_congr_left fun h => and_iff_right (b h)
    rw [e, e', Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to fun u hu => ((ht u).1 hu).2]
    refine Finset.sum_congr rfl fun v hv => ?_
    have wv := sub ((hs v.place).1 (by simpa))
    rw [← card v wv, ← sum wv (ov v wv)]
    refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, ht]
    exact ⟨fun h => h.2 ▸ h.1.1, fun h => by simp [ov v wv u h, h, hv]⟩
  have a := key (E.isPrimeSet_P F.le) E.P_subset
  have d : F'.d = F'.G.relIndex F.G * F.d := (Subgroup.relIndex_mul_relIndex _ _ _ le F.le).symm
  rw [degOn_P] at a
  refine ⟨A, f1, fun w hw => (big w hw).trans (deg w hw).ge, fun w hw => ?_, fun _ h => h.1, st, ?_, ?_, ?_⟩
  · rw [deg w hw, d]; exact Nat.mul_le_mul (by omega) (locDeg_le_d hw)
  · rw [a, key (E.isPrimeSet_conjugatePlaces F.le) E.Pbar_subset_pPlaces, degOn_Pbar_eq_d]
  all_goals simp only [a, d, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

end ArtinAllFields.EisensteinLadder.Sds
