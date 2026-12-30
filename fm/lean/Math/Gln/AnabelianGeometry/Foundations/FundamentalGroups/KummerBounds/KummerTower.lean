import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.KummerStep

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

abbrev adjoinKummerRoots (M : IntermediateField F (twT K F E l S)) {r : ℕ} (ys : Fin r → twT K F E l S) :
    IntermediateField F (twT K F E l S) :=
  IntermediateField.adjoin F ((M : Set (twT K F E l S)) ∪ Set.range ys)

theorem le_adjoinKummerRoots (M : IntermediateField F (twT K F E l S)) {r : ℕ} (ys : Fin r → twT K F E l S) :
    M ≤ adjoinKummerRoots M ys :=
  fun x hx => IntermediateField.subset_adjoin F _ (Or.inl hx)

theorem mem_adjoinKummerRoots (M : IntermediateField F (twT K F E l S)) {r : ℕ} (ys : Fin r → twT K F E l S)
    (t : Fin r) : ys t ∈ adjoinKummerRoots M ys :=
  IntermediateField.subset_adjoin F _ (Or.inr ⟨t, rfl⟩)

theorem adjoinKummerRoots_fin_zero (M : IntermediateField F (twT K F E l S)) (ys : Fin 0 → twT K F E l S) :
    adjoinKummerRoots M ys = M := by
  apply le_antisymm _ (le_adjoinKummerRoots M ys)
  rw [IntermediateField.adjoin_le_iff]
  refine Set.union_subset (subset_refl _) ?_
  rintro _ ⟨t, -⟩
  exact t.elim0

theorem kummerTower_bounds (hK4 : KummerRootOrderDvdIntermediate) (hK : IsAlgClosed K) (hF : IsFunField K F) (hEc : IsAlgClosed E)
    (hA : Algebra.IsAlgebraic F E) (hl : l.Prime) (hlK : (l : K) ≠ 0) (hS : S.Finite)
    (M : IntermediateField F (twT K F E l S)) [FiniteDimensional F M] {g s : ℕ}
    (hg : letI := intermediateConstantsAlgebra (K := K) M; IsGenus K M g) (hOv : (intermediatePlacesOver S M).Finite)
    (hs : (intermediatePlacesOver S M).ncard ≤ s) :
    ∀ (r : ℕ) (ys : Fin r → twT K F E l S), (∀ t, ys t ^ l ∈ M) →
      FiniteDimensional F (adjoinKummerRoots M ys) ∧
      Module.finrank F (adjoinKummerRoots M ys) ≤ l ^ r * Module.finrank F M ∧
      (∃ g' : ℕ, g' ≤ l ^ r * (g + r * s) ∧
        (letI := intermediateConstantsAlgebra (K := K) (adjoinKummerRoots M ys); IsGenus K (adjoinKummerRoots M ys) g')) ∧
      (intermediatePlacesOver S (adjoinKummerRoots M ys)).Finite ∧ (intermediatePlacesOver S (adjoinKummerRoots M ys)).ncard ≤ l ^ r * s := by
  intro r
  induction r with
  | zero =>
    intro ys _
    rw [adjoinKummerRoots_fin_zero M ys]
    refine ⟨inferInstance, by simp, ⟨g, by simp, hg⟩, hOv, by simpa using hs⟩
  | succ r ih =>
    intro ys hys
    set ys0 : Fin r → twT K F E l S := fun i => ys (Fin.castSucc i) with hys0
    obtain ⟨hfd0, hrk0, ⟨g0, hyp407, hg0⟩, hOv0, hs0⟩ := ih ys0 (fun i => hys _)
    haveI := hfd0
    set M0 := adjoinKummerRoots M ys0 with hM0
    set y := ys (Fin.last r) with hy
    have hMM0 : M ≤ M0 := le_adjoinKummerRoots M ys0
    have hyl : y ^ l ∈ M0 := hMM0 (hys _)
    have hyM' : y ∈ adjoinKummerRoots M ys := mem_adjoinKummerRoots M ys _
    have hM0M' : M0 ≤ adjoinKummerRoots M ys := by
      rw [hM0, IntermediateField.adjoin_le_iff]
      refine Set.union_subset (le_adjoinKummerRoots M ys) ?_
      rintro _ ⟨i, rfl⟩
      exact mem_adjoinKummerRoots M ys _
    have hM'le : adjoinKummerRoots M ys ≤ IntermediateField.adjoin F ((M0 : Set (twT K F E l S)) ∪ {y}) := by
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (fun x hx => IntermediateField.subset_adjoin F _ (Or.inl (hMM0 hx))) ?_
      rintro _ ⟨t, rfl⟩
      induction t using Fin.lastCases with
      | last => exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
      | cast i => exact IntermediateField.subset_adjoin F _ (Or.inl (mem_adjoinKummerRoots M ys0 i))
    obtain ⟨hfd, hrk, ⟨g', hg'le, hg'⟩, hOv', hs'⟩ :=
      kummer_step_degree_genus_bound hK4 hK hF hEc hA hl hlK hS M0 (adjoinKummerRoots M ys) y hyl hyM' hM0M' hM'le hg0 hOv0 hs0
    refine ⟨hfd, ?_, ⟨g', ?_, hg'⟩, hOv', ?_⟩
    · calc Module.finrank F (adjoinKummerRoots M ys) ≤ l * Module.finrank F M0 := hrk
        _ ≤ l * (l ^ r * Module.finrank F M) := Nat.mul_le_mul_left _ hrk0
        _ = l ^ (r + 1) * Module.finrank F M := by ring
    · calc g' ≤ l * g0 + l * (l ^ r * s) := hg'le
        _ ≤ l * (l ^ r * (g + r * s)) + l * (l ^ r * s) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hyp407) _
        _ = l ^ (r + 1) * (g + (r + 1) * s) := by ring
    · calc (intermediatePlacesOver S (adjoinKummerRoots M ys)).ncard ≤ l * (l ^ r * s) := hs'
        _ = l ^ (r + 1) * s := by ring

end UltralimitFunctionField
end G
end PadicSections
