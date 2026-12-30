import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10

noncomputable section
open Classical

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem forgetOuterInjectiveOnFixed_of_moduliFrame (h3 : ModuliFrameLemmas.All) : ForgetOuterInjectiveOnFixed := by
  intro I J _ _ _ j a T y hT hy hc hf
  have hlam : Lam [Set.range j] := by
    intro A hA B hB
    simp only [List.mem_singleton] at hA hB
    subst hA hB
    exact Or.inl le_rfl
  obtain ⟨o, ho⟩ := ((h3.ord I).1 [Set.range j] hlam).1
  have hA : Itv o (Set.range j) := ho _ (List.mem_singleton_self _)
  obtain ⟨g, hg, hgA⟩ := (h3.ro I a o).2 (Set.range j) T hT hA
  have htor : Tor o [Set.range j] a g := ⟨hg, hlam, ho⟩
  have hsib : ∀ i k, Sib [Set.range j] (Set.range j) i k ↔ i = k := by
    intro i k
    constructor
    · rintro (h | ⟨B, hB, hBA, -, -⟩)
      · exact h
      · simp only [List.mem_singleton] at hB
        subst hB
        exact absurd hBA (lt_irrefl _)
    · exact Or.inl
  have hrp : IsChildRepresentative [Set.range j] (Set.range j) j := by
    refine ⟨Or.inl (List.mem_singleton_self _), fun k => ⟨k, rfl⟩, ?_⟩
    rintro i ⟨k, rfl⟩
    refine ⟨k, (hsib _ _).2 rfl, fun k' hk' => ?_⟩
    exact j.injective ((hsib _ _).1 hk').symm
  have hcard : 3 ≤ Nat.card (Option J) := by
    have := Finite.one_lt_card (α := J)
    rw [Finite.card_option]
    omega
  have hbij := ((h3.fx I (Option J) o [Set.range j] a g (Set.range j) j none htor hrp
    (fun i hi => (hsib _ _).1 hi)).1 hcard)
  have hmem : y ∈ ((dec [Set.range j] a g ⊓ PadicSections.GrothendieckTeichmullerTheory.PointPushingSubgroup (j none) a : Subgroup _) : Set (G (M I))) := by
    refine ⟨⟨hy.1, Subgroup.mem_centralizer_iff.2 ?_⟩, ⟨hy.1, hy.2⟩⟩
    rintro h ⟨B, hB, rfl⟩
    simp only [List.mem_singleton, Set.mem_setOf_eq] at hB
    subst hB
    rw [hgA]
    exact hc.symm.eq
  have hone : (1 : G (M I)) ∈ ((dec [Set.range j] a g ⊓ PadicSections.GrothendieckTeichmullerTheory.PointPushingSubgroup (j none) a : Subgroup _) : Set (G (M I))) :=
    Subgroup.one_mem _
  exact hbij.injOn hmem hone (by rw [hf, map_one])

end PadicSections.GrothendieckTeichmullerTheory.R
