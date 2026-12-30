import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.SeparableFixedField

open Polynomial

namespace PadicSections
namespace G

theorem lagrange_interpolate_coeff_mem {F A : Type} [Field F] [Field A] [Algebra F A] [DecidableEq A]
    (T : IntermediateField F A)
    (S : Finset A) (s : A → A) (hS : ∀ α ∈ S, α ∈ T) (hs : ∀ α ∈ S, s α ∈ T) :
    ∀ n, (Lagrange.interpolate S id s).coeff n ∈ T := by
  have hmem : Lagrange.interpolate S id s ∈ Polynomial.lifts (algebraMap T A) := by
    rw [Lagrange.interpolate_apply]
    refine Subsemiring.sum_mem _ fun i hi => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨C ⟨s i, hs i hi⟩, by simp⟩
    · unfold Lagrange.basis
      refine Subsemiring.prod_mem _ fun j hj => ?_
      have hj' := Finset.mem_of_mem_erase hj
      refine ⟨C (⟨id i, hS i hi⟩ - ⟨id j, hS j hj'⟩)⁻¹ * (X - C ⟨id j, hS j hj'⟩), ?_⟩
      simp [Lagrange.basisDivisor]
  intro n
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem n
  rw [← hc]; exact c.2

end G
end PadicSections

namespace PadicSections
namespace G

theorem lagrange_descent {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]
    [Algebra.IsAlgebraic F A] [DecidableEq A] (E : IntermediateField F A) (S : Finset A)
    (s : A → A) (hS : ∀ τ ∈ E.fixingSubgroup, ∀ α ∈ S, τ α ∈ S)
    (hs : ∀ τ ∈ E.fixingSubgroup, ∀ α ∈ S, s (τ α) = τ (s α))
    (hsep : ∀ α ∈ S, IsSeparable F α ∧ IsSeparable F (s α)) :
    ∃ B : A[X], (∀ n, B.coeff n ∈ E) ∧ ∀ α ∈ S, B.eval α = s α := by
  set B := Lagrange.interpolate S id s with hB
  have hev : ∀ α ∈ S, B.eval α = s α := fun α hα =>
    Lagrange.eval_interpolate_at_node s (Set.injOn_id _) hα
  have hdeg : B.degree < S.card := Lagrange.degree_interpolate_lt s (Set.injOn_id _)
  refine ⟨B, fun n => ?_, hev⟩
  have hsepc : B.coeff n ∈ separableClosure F A :=
    lagrange_interpolate_coeff_mem (separableClosure F A) S s
      (fun α hα => mem_separableClosure_iff.2 (hsep α hα).1)
      (fun α hα => mem_separableClosure_iff.2 (hsep α hα).2) n
  have hfix : ∀ τ ∈ E.fixingSubgroup, τ (B.coeff n) = B.coeff n := by
    intro τ hτ
    have hmap : B.map (τ : A →+* A) = B := by
      apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq S
      · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ hdeg)
        rw [degree_map]; exact hdeg
      · intro α hα
        have hτi : τ⁻¹ ∈ E.fixingSubgroup := inv_mem hτ
        have h1 : τ⁻¹ α ∈ S := hS _ hτi α hα
        have h2 : α = (τ : A →+* A) (τ⁻¹ α) := by
          show α = τ (τ⁻¹ α)
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        rw [eval_map, h2, eval₂_at_apply, hev _ h1, hs _ hτi α hα, ← h2]
        show τ (τ⁻¹ (s α)) = _
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        exact (hev α hα).symm
    have := congrArg (fun q => q.coeff n) hmap
    simpa [coeff_map] using this
  have hmem : B.coeff n ∈ separableFixedField E.fixingSubgroup :=
    mem_sepFix.2 ⟨hfix, mem_separableClosure_iff.1 hsepc⟩
  exact separableFixedField_le E le_rfl hmem

end G
end PadicSections
