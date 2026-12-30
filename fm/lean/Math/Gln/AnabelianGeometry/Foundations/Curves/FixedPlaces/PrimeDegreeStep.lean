import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzStatements
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.KummerGenerator
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceCount
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem hurwitzPrimeDegreeGalois_holds : HurwitzPrimeDegreeGalois := by
  intro l hl K F₁ F₂ _ _ _ _ _ _ _ _ _ _ hlK hF hr g₁ g₂ h₁ h₂
  classical
  obtain ⟨y, f, hy, htop, hf⟩ := exists_kummer_generator_of_finrank_prime (K := K) hl hlK hr
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base K F₁ hF).2.2.1 (f : F₁) f.ne_zero
  obtain ⟨g0, hg0⟩ := exists_nat_isGenus (ka := K) hF
  have hgg : g₁ = (g0 : ℤ) := grdOne2R5_genus_unique h₁ hg0
  subst hgg
  have hyp : twHyp K F₁ g0 l := ⟨‹IsAlgClosed K›, hF, hg0, hl.one_lt.le, hlK⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (HPlace K F₁), ∀ V, V ∈ S ↔ ¬ (l : ℤ) ∣ D V :=
    ⟨D.support.filter (fun V => ¬ (l : ℤ) ∣ D V), fun V => by
      rw [Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h (h0 ▸ dvd_zero _), h⟩⟩⟩
  have hSU : ∀ T : Finset (HPlace K F₁), S ⊆ T → f ∈ twU K F₁ T l := by
    intro T hST
    refine ⟨D, hD, fun V hV => ?_⟩
    by_contra h
    exact hV (hST ((hS V).2 h))
  have hfilt : ∀ T : Finset (HPlace K F₁), S ⊆ T → T.filter (fun V => ¬ (l : ℤ) ∣ D V) = S := by
    intro T hST
    ext V
    rw [Finset.mem_filter, hS]
    exact ⟨fun h => h.2, fun h => ⟨hST ((hS V).2 h), h⟩⟩
  have hcnt : ∀ T : Finset (HPlace K F₁), S ⊆ T →
      ({W : HPlace K F₂ | twOverS K F₁ T F₂ W.1}.ncard : ℤ) =
        (l : ℤ) * T.card - ((l : ℤ) - 1) * S.card := by
    intro T hST
    have := (kummerCoverHurwitzFormula_holds K F₁ T g0 l hyp hl f (hSU T hST) hf D hD F₂ y hy htop).2.2
    rwa [hfilt T hST] at this
  have hgen := (kummerCoverHurwitzFormula_holds K F₁ S g0 l hyp hl f (hSU S le_rfl) hf D hD F₂ y hy htop).2.1 g₂ h₂
  rw [hfilt S le_rfl] at hgen
  have hl1 : (1 : ℤ) < l := by exact_mod_cast hl.one_lt
  have hfinT : ∀ T : Finset (HPlace K F₁), S ⊆ T → 0 < T.card →
      {W : HPlace K F₂ | twOverS K F₁ T F₂ W.1}.Finite := by
    intro T hST hT
    apply Set.finite_of_ncard_pos
    have h := hcnt T hST
    have hle' : (S.card : ℤ) ≤ T.card := by exact_mod_cast Finset.card_le_card hST
    have hT' : (0 : ℤ) < T.card := by exact_mod_cast hT
    have : (0 : ℤ) < ({W : HPlace K F₂ | twOverS K F₁ T F₂ W.1}.ncard : ℤ) := by
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hle' (by linarith : (0 : ℤ) ≤ l - 1)]
    exact_mod_cast this
  have hS0 : {W : HPlace K F₂ | twOverS K F₁ S F₂ W.1}.ncard = S.card := by
    have h := hcnt S le_rfl
    have : ({W : HPlace K F₂ | twOverS K F₁ S F₂ W.1}.ncard : ℤ) = S.card := by rw [h]; ring
    exact_mod_cast this
  have hOne : placesWithUniqueExtension K F₁ F₂ = (S : Set (HPlace K F₁)) := by
    ext V
    simp only [placesWithUniqueExtension, Set.mem_ofPred_eq, Finset.mem_coe]
    by_cases hV : V ∈ S
    · simp only [hV, iff_true]
      have hfin := hfinT S le_rfl (Finset.card_pos.2 ⟨V, hV⟩)
      have hu := places_over_insert_eq_union (E := F₂) (S.erase V) V
      rw [Finset.insert_erase hV] at hu
      have hd := disjoint_places_over_of_notMem (E := F₂) (S.erase V) V (Finset.notMem_erase V S)
      have hf1 : {W : HPlace K F₂ | twOverS K F₁ (S.erase V) F₂ W.1}.Finite :=
        hfin.subset (by rw [hu]; exact Set.subset_union_left)
      have hf2 : {Q : HPlace K F₂ | Q.1.comap (algebraMap F₁ F₂) = V.1}.Finite :=
        hfin.subset (by rw [hu]; exact Set.subset_union_right)
      have hsum := Set.ncard_union_eq hd hf1 hf2
      rw [← hu, hS0] at hsum
      have hlow := card_le_ncard_places_over (E := F₂) (S.erase V) hf1
      have hpos : 0 < {Q : HPlace K F₂ | Q.1.comap (algebraMap F₁ F₂) = V.1}.ncard :=
        (Set.ncard_pos hf2).2 (exists_place_comap_eq₆ (E := F₂) V)
      have herase := Finset.card_erase_add_one hV
      omega
    · simp only [hV, iff_false]
      have hST : S ⊆ insert V S := Finset.subset_insert V S
      have hcard' : (insert V S).card = S.card + 1 := Finset.card_insert_of_notMem hV
      have hfin := hfinT _ hST (by omega)
      have hu := places_over_insert_eq_union (E := F₂) S V
      have hd := disjoint_places_over_of_notMem (E := F₂) S V hV
      have hf1 : {W : HPlace K F₂ | twOverS K F₁ S F₂ W.1}.Finite :=
        hfin.subset (by rw [hu]; exact Set.subset_union_left)
      have hf2 : {Q : HPlace K F₂ | Q.1.comap (algebraMap F₁ F₂) = V.1}.Finite :=
        hfin.subset (by rw [hu]; exact Set.subset_union_right)
      have hsum := Set.ncard_union_eq hd hf1 hf2
      rw [← hu, hS0] at hsum
      have e1 : ({W : HPlace K F₂ | twOverS K F₁ (insert V S) F₂ W.1}.ncard : ℤ) = S.card + l := by
        rw [hcnt _ hST, hcard']; push_cast; ring
      have e2 : {W : HPlace K F₂ | twOverS K F₁ (insert V S) F₂ W.1}.ncard = S.card + l := by
        exact_mod_cast e1
      have := hl.one_lt
      omega
  refine ⟨hOne ▸ S.finite_toSet, ?_⟩
  rw [hOne, Set.ncard_coe_finset]
  linear_combination -hgen

end G
end PadicSections
