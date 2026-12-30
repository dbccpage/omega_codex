import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace DivisorMinimum
open PadicSections.B
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k F'] [Algebra K L] [Algebra F' L]
def divisorMin {n : ℕ} (D : Fin (n + 1) → HDiv K L) : HDiv K L :=
  Finsupp.onFinset (Finset.univ.biUnion fun i => (D i).support) (fun R => Finset.univ.inf' Finset.univ_nonempty (fun i => D i R))
    (fun R hR => by
      by_contra hS
      apply hR
      have h0 : ∀ i, D i R = 0 := fun i => by
        by_contra h; exact hS (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
      simp [h0])
theorem divisorMin_apply {n : ℕ} (D : Fin (n + 1) → HDiv K L) (R : HPlace K L) :
    divisorMin D R = Finset.univ.inf' Finset.univ_nonempty (fun i => D i R) := rfl
theorem red_min (U : ValuationSubring K) {n : ℕ} (D : Fin (n + 1) → HDiv K L) (D' : Fin (n + 1) → HDiv k F') (E : HDiv k F')
    (hred : ∀ i P, D' i P = ∑ R ∈ (D i).support.filter (fun R => IsCompositePlace U R P), D i R)
    (hinj : ∀ R ∈ Finset.univ.biUnion (fun i => (D i).support), ∀ R' ∈ Finset.univ.biUnion (fun i => (D i).support),
      ∀ P : HPlace k F', IsCompositePlace U R P → IsCompositePlace U R' P → R = R')
    (hE : ∀ P, IsLeast (Set.range fun i => D' i P) (E P)) (P : HPlace k F') :
    E P = ∑ R ∈ (divisorMin D).support.filter (fun R => IsCompositePlace U R P), divisorMin D R := by
  set S := Finset.univ.biUnion (fun i => (D i).support)
  have hsupp : (divisorMin D).support ⊆ S := Finsupp.support_onFinset_subset
  by_cases hex : ∃ R0 ∈ S, IsCompositePlace U R0 P
  · obtain ⟨R0, hR0S, hR0⟩ := hex
    have hD' : ∀ i, D' i P = D i R0 := by
      intro i
      rw [hred i P]
      by_cases hm : R0 ∈ (D i).support
      · refine Finset.sum_eq_single_of_mem R0 (Finset.mem_filter.2 ⟨hm, hR0⟩) fun R hR hne => ?_
        exact absurd (hinj R (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hR).1⟩) R0 hR0S P
          (Finset.mem_filter.1 hR).2 hR0) hne
      · rw [Finsupp.notMem_support_iff.1 hm]
        refine Finset.sum_eq_zero fun R hR => ?_
        have := hinj R (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hR).1⟩) R0 hR0S P
          (Finset.mem_filter.1 hR).2 hR0
        subst this; exact absurd (Finset.mem_filter.1 hR).1 hm
    have hEP : E P = divisorMin D R0 := by
      rw [divisorMin_apply]
      obtain ⟨⟨i1, hi1⟩, hlow⟩ := hE P
      refine le_antisymm ?_ ?_
      · exact Finset.le_inf' _ _ fun i _ => by rw [← hD' i]; exact hlow ⟨i, rfl⟩
      · rw [← hi1]; show _ ≤ D' i1 P; rw [hD' i1]; exact Finset.inf'_le _ (Finset.mem_univ _)
    rw [hEP]
    by_cases hm : R0 ∈ (divisorMin D).support
    · exact (Finset.sum_eq_single_of_mem R0 (Finset.mem_filter.2 ⟨hm, hR0⟩) fun R hR hne =>
        absurd (hinj R (hsupp (Finset.mem_filter.1 hR).1) R0 hR0S P (Finset.mem_filter.1 hR).2 hR0) hne).symm
    · rw [Finsupp.notMem_support_iff.1 hm]
      refine (Finset.sum_eq_zero fun R hR => ?_).symm
      have := hinj R (hsupp (Finset.mem_filter.1 hR).1) R0 hR0S P (Finset.mem_filter.1 hR).2 hR0
      subst this; exact absurd (Finset.mem_filter.1 hR).1 hm
  · push Not at hex
    have hD' : ∀ i, D' i P = 0 := fun i => by
      rw [hred i P]
      exact Finset.sum_eq_zero fun R hR =>
        absurd (Finset.mem_filter.1 hR).2 (hex R (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hR).1⟩))
    have hEP : E P = 0 := by
      obtain ⟨⟨i1, hi1⟩, -⟩ := hE P; rw [← hi1]; exact hD' i1
    rw [hEP]
    exact (Finset.sum_eq_zero fun R hR => absurd (Finset.mem_filter.1 hR).2 (hex R (hsupp (Finset.mem_filter.1 hR).1))).symm
end DivisorMinimum
end PadicSections.G.LocalCurveModels
