import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ThroughGivenPlace

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def MultiplicityExcess (D : HDiv k F) : ℕ := D.sum fun _ n => n.natAbs - 1

theorem multiplicityExcess_eq_sum (D : HDiv k F) (U : Finset (HPlace k F)) (hU : D.support ⊆ U) :
    MultiplicityExcess D = ∑ V ∈ U, ((D V).natAbs - 1) :=
  Finsupp.sum_of_support_subset D hU _ fun _ _ => by simp

theorem reduced_of_multiplicityExcess_eq_zero {D : HDiv k F} (h : MultiplicityExcess D = 0) : IsReducedDivisor₂ D := by
  classical
  intro V
  by_cases hV : V ∈ D.support
  · have e := multiplicityExcess_eq_sum D D.support subset_rfl
    rw [h] at e
    have := (Finset.sum_eq_zero_iff.1 e.symm) V hV
    omega
  · right; right; exact Finsupp.notMem_support_iff.1 hV

theorem exists_multiplicityExcess_sub_smul_lt [IsAlgClosed k] (hF : IsFunField k F) (Z D : HDiv k F)
    (hoff : ∀ V, Z V ≠ 0 → D V = 0) (hnr : ¬ IsReducedDivisor₂ D) :
    ∃ R0 : HDiv k F, IsReducedDivisor₂ R0 ∧ R0 ∈ Prin k F ∧ ∃ σ : ℤ,
      MultiplicityExcess (D - σ • R0) < MultiplicityExcess D ∧ ∀ V, Z V ≠ 0 → (D - σ • R0) V = 0 := by
  classical
  unfold IsReducedDivisor₂ at hnr
  push Not at hnr
  obtain ⟨x, hx1, hx2, hx0⟩ := hnr
  obtain ⟨h, R0, h0, hR0, hred, hRx, hoffR⟩ := exists_reduced_principal_divisor_through_place hF x (ReducedDivisorOfSupport (D.support ∪ Z.support))
  have hR0V : ∀ V, V ≠ x → (D V ≠ 0 ∨ Z V ≠ 0) → R0 V = 0 := by
    intro V hne hV
    refine hoffR V hne ?_
    rw [reducedDivisorOfSupport_apply, if_pos (Finset.mem_union.2 (hV.imp Finsupp.mem_support_iff.2
      Finsupp.mem_support_iff.2))]
    exact one_ne_zero
  have hRx1 : R0 x = 1 ∨ R0 x = -1 := by
    rcases hred x with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e hRx
  refine ⟨R0, hred, ⟨h, h0, hR0⟩, R0 x * (if 0 < D x then 1 else -1), ?_, ?_⟩
  · set σ := R0 x * (if 0 < D x then 1 else -1)
    have hσ : σ = 1 ∨ σ = -1 := by
      simp only [σ]; split_ifs <;> rcases hRx1 with e | e <;> rw [e] <;> norm_num
    have happ : ∀ V, (D - σ • R0) V = D V - σ * R0 V := fun V => by simp
    set U := D.support ∪ R0.support
    have hsub : (D - σ • R0).support ⊆ U := by
      intro V hV
      rw [Finsupp.mem_support_iff, happ] at hV
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at hV
      simp at hV
    rw [multiplicityExcess_eq_sum _ U hsub, multiplicityExcess_eq_sum D U Finset.subset_union_left]
    apply Finset.sum_lt_sum
    · intro V _
      rw [happ]
      by_cases hVx : V = x
      · subst hVx
        simp only [σ]
        split_ifs with hp <;> rcases hRx1 with e | e <;> rw [e] <;> omega
      · by_cases hDV : D V = 0
        · rw [hDV]
          rcases hred V with e | e | e <;> rcases hσ with f | f <;> rw [e, f] <;> omega
        · rw [hR0V V hVx (Or.inl hDV)]; omega
    · refine ⟨x, Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hx0), ?_⟩
      rw [happ]
      simp only [σ]
      split_ifs with hp <;> rcases hRx1 with e | e <;> rw [e] <;> omega
  · intro V hZ
    have hDV := hoff V hZ
    have hVx : V ≠ x := by rintro rfl; exact hx0 hDV
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hDV, hR0V V hVx (Or.inr hZ)]
    simp

end G
end PadicSections
