import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.LevelChange
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal

namespace ArtinAllFieldsProofs.TripleLevelChange
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem degOn_bar (E' : ImagQuad p) (hK : F.K ≤ E'.E) : F.degOn E'.ConjugatePlaces = F.G.index / 2 := by
  classical
  have hb : IsBalanced E' F.K (pPlaces p) E'.ConjugatePlaces := IsBalanced.tilde hK (isLevel_pPlaces F.G)
  obtain ⟨s, hs, e⟩ := ArtinAllFields.Fld.exists_degOn_eq (F := F) (E'.isPrimeSet_conjugatePlaces (K := F.G) hK)
  have hm : ∀ i : s, i.1.place ∈ E'.ConjugatePlaces := fun i => (hs _).1 (by rw [F.prime_place]; exact i.2)
  have hr : IsReps F.G E'.ConjugatePlaces fun i : s => i.1.place :=
    ⟨hm, fun w hw => ⟨⟨F.prime w, (hs w).2 hw⟩, F.prime_eq_iff.1 (F.prime_place _).symm⟩,
      fun i j g hg h => Subtype.ext (by simpa only [F.prime_smul hg, F.prime_place] using congrArg F.prime h)⟩
  have := Selmer.sum_pDeg_balanced hb hr
  rw [Selmer.sum_pDeg_eq (Z := E'.ConjugatePlaces) fun i => ⟨fun _ => hm i, fun h => h.1⟩] at this
  rw [e, ← Finset.sum_coe_sort, ← this]
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hm) (fun i => i.1.1.place.locDeg F.G)
    (fun i => i.1.place.locDeg F.G) fun _ => rfl).symm

theorem two_d : F.G.index / 2 = F.d := by
  have := Subgroup.relIndex_mul_index (show F.G ≤ E.E.toSubgroup from F.le)
  rw [E.index_eq] at this
  rw [← this, Fld.d, Nat.mul_div_cancel _ two_pos]

theorem exists_wild {N : ℕ} {A : Set (Place p)} (hA : F.IsBase N A) (side : Bool) (q : Prop) :
    ∃ v : F.Prime, Wild v ∧ up v = side ∧ (v.place ∈ A ↔ q) := by
  classical
  let B := if side then E.P else E.ConjugatePlaces
  have hB : IsPrimeSet F.G B := by
    by_cases h : side = true
    · simpa [B, h] using (E.isPrimeSet_P (K := F.G) F.le)
    · simpa [B, h] using (E.isPrimeSet_conjugatePlaces (K := F.G) F.le)
  have hd : F.degOn B = F.d := by
    by_cases h : side = true
    · simpa [B, h, ImagQuad.star_Pbar_eq_P, two_d] using degOn_bar (F := F) E.star F.le
    · simpa [B, h, two_d] using degOn_bar (F := F) E F.le
  have pos : 0 < F.d := by
    have : F.K.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have e := Subgroup.relIndex_mul_index (show F.G ≤ E.E.toSubgroup from F.le)
    exact Nat.pos_of_ne_zero fun h => this (by rw [← e]; exact by simp [show F.G.relIndex E.E = 0 from h])
  have hAB : IsPrimeSet F.G (A ∩ B) := ⟨fun g hg w hw => ⟨hA.stable g hg w hw.1, hB.stable g hg w hw.2⟩,
    hB.finite.subset (Set.image_mono Set.inter_subset_right)⟩
  have hlo : 0 < F.degOn (A ∩ B) ∧ 2 * F.degOn (A ∩ B) ≤ F.d := by
    have h1 := hA.half_ge
    have h2 := hA.half_le
    have h3 := hA.half_eq
    by_cases h : side = true <;> simp only [B, h, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨s, hs, es⟩ := ArtinAllFields.Fld.exists_degOn_eq hAB
  obtain ⟨t, ht, et⟩ := ArtinAllFields.Fld.exists_degOn_eq hB
  have hv : ∀ v : F.Prime, v.place ∈ B → Wild v ∧ up v = side := fun v hv => by
    by_cases h : side = true
    · simp only [B, h, ↓reduceIte] at hv
      exact ⟨E.P_subset hv, by simp [up, h, hv]⟩
    · simp only [B, h, ↓reduceIte, Bool.false_eq_true] at hv
      simp only [Bool.not_eq_true] at h
      exact ⟨hv.1, by simp [up, h, hv.2]⟩
  by_cases hq : q
  · obtain ⟨v, hvs⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [es, h] at hlo
    have := (hs v.place).1 (by rw [F.prime_place]; exact hvs)
    exact ⟨v, (hv v this.2).1, (hv v this.2).2, iff_of_true this.1 hq⟩
  · by_contra hc
    simp only [not_exists, not_and] at hc
    have : s = t := Finset.ext fun v => by
      have a := hs v.place
      have c := ht v.place
      rw [F.prime_place] at a c
      rw [a, c]
      exact ⟨fun h => h.2, fun h => ⟨by_contra fun k => hc v (hv v h).1 (hv v h).2 (iff_of_false k hq), h⟩⟩
    rw [this] at es
    omega

end ArtinAllFieldsProofs.TripleLevelChange
