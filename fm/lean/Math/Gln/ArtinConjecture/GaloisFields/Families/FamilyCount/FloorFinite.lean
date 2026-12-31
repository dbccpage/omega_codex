import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.NearlyEquivalentMembers
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

theorem floorFin : ArtinGalois.AutomorphicHeckeAnalysis.FloorFinP := by
  intro pr k _ _ hk Tw e
  by_contra hinf
  obtain ⟨C, c, hB⟩ := pr.brumleyThornerZaman₂ k Tw.N
  set Q := conductorBound Tw e
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈c * Q ^ C⌉₊ + 1)
  have hne : s.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨f0, -⟩ := hs ht0
  haveI : Nonempty (RamanujanSelberg.Form k) := ⟨f0⟩
  have hfl : ∀ t ∈ s, ∃ f, Tw.Member e t f := fun t ht => hs ht
  choose! fm hfm using hfl
  let g : Fin s.card → RamanujanSelberg.Form k := fun i => fm (s.equivFin.symm i).1
  have hbt : ∀ i, IsNormalizedForm (g i) ∧ (g i).n ≤ Tw.N ∧ cond (g i) ≤ Q := fun i =>
    ⟨member_normalizedAndRankLe pr.tree (hfm _ (s.equivFin.symm i).2), (member_n (hfm _ (s.equivFin.symm i).2)).le,
      member_cond pr hk (hfm _ (s.equivFin.symm i).2)⟩
  have hnear : ∀ i j, ArtinGalois.Pair.Near (g i) (g j) → i = j := fun i j h =>
    s.equivFin.symm.injective (Subtype.ext (near_eq pr (hfm _ (s.equivFin.symm i).2) (hfm _ (s.equivFin.symm j).2) h))
  have h1 := hB Q s.card g (one_le_qBd Tw e) hbt hnear
  rw [hcard] at h1
  push_cast at h1
  have h2 := Nat.le_ceil (c * Q ^ C)
  linarith

end ArtinGaloisProofs.FamilyCount
