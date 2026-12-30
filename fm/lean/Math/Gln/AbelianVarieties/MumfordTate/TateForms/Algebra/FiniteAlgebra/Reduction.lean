import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem finiteAlgebra_reduction_holds : FiniteAlgebraReductionProperty := by
  intro k P Q _ _ _ _ _ _ _ _ _ _
  haveI : IsArtinianRing P := IsArtinianRing.of_finite k P
  haveI : IsSemisimpleRing P := IsArtinianRing.isSemisimpleRing_of_isReduced P
  obtain ⟨A, ⟨x, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (R := P) (M := P)
    (Set.range fun x : Q => LinearMap.ker (LinearMap.toSpanSingleton P Q x)) (Set.range_nonempty _)
  obtain ⟨e, he, hspan⟩ :=
    IsSemisimpleRing.ideal_eq_span_idempotent (LinearMap.ker (LinearMap.toSpanSingleton P Q x))
  have hemem : e ∈ LinearMap.ker (LinearMap.toSpanSingleton P Q x) := by
    rw [hspan]; exact Ideal.subset_span (Set.mem_singleton e)
  have hex : e • x = 0 := by simpa using hemem
  have hall : ∀ y : Q, e • y = 0 := by
    intro y
    by_contra hy
    have hsub : LinearMap.ker (LinearMap.toSpanSingleton P Q (x + e • y)) <
        LinearMap.ker (LinearMap.toSpanSingleton P Q x) := by
      refine lt_of_le_of_ne ?_ ?_
      · intro r hr
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr ⊢
        have a1 : e • (r • x) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hex, smul_zero]
        have a2 : e • (r • (e • y)) = r • (e • y) := by
          simp only [smul_smul]; congr 1; rw [mul_left_comm, he.eq]
        have h1 : r • (e • y) = 0 := by
          have h2 := congrArg (e • ·) hr
          simp only [smul_add, smul_zero] at h2
          rwa [a1, a2, zero_add] at h2
        rwa [smul_add, h1, add_zero] at hr
      · intro heq
        apply hy
        have h3 : e ∈ LinearMap.ker (LinearMap.toSpanSingleton P Q (x + e • y)) := by
          rw [heq]; exact hemem
        simpa [smul_add, hex, smul_smul, he.eq] using h3
    exact hmin _ ⟨x + e • y, rfl⟩ hsub
  refine ⟨e, he.eq, hall, ?_⟩
  let f : LinearMap.ker (LinearMap.mulLeft k e) →ₗ[k] Q :=
    { toFun := fun r => (r : P) • x
      map_add' := fun a b => add_smul (a : P) (b : P) x
      map_smul' := fun c r => smul_assoc c (r : P) x }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  have hr1 : e * (r : P) = 0 := by
    have h4 := r.2
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at h4
    exact h4
  have hr2 : (r : P) ∈ LinearMap.ker (LinearMap.toSpanSingleton P Q x) := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact hr
  rw [hspan, Ideal.mem_span_singleton'] at hr2
  obtain ⟨s, hs⟩ := hr2
  apply Subtype.ext
  have : e * (r : P) = (r : P) := by rw [← hs, mul_comm s e, ← mul_assoc, he.eq]
  rw [this] at hr1
  simpa using hr1

end MumfordTateTateForms.LU
