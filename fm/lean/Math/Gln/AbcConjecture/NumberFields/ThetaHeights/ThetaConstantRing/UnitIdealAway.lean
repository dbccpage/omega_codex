module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameJacobiansUnitIdeal

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

theorem unit_ideal_of_radical_membership_holds : UnitIdealOfRadicalMembership := by
  intro A _ ι φ σ θ W χ e ch hch hχ hW
  set J := Ideal.span (Set.range W)
  set f := algebraMap A (Localization.Away ch)
  have hspan : Ideal.span (Set.range fun x => f (W x)) = J.map f := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hspan, ← Ideal.radical_eq_top]
  have hmul : ∀ a, ∀ x ∈ Ideal.span (Set.range χ), x * θ a ^ e ∈ J.radical := by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hW s a
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using add_mem hx hy
    | smul r x _ hx => simpa [mul_assoc] using J.radical.mul_mem_left r hx
  have hu : IsUnit (f ch) := IsLocalization.Away.algebraMap_isUnit ch
  have hθ : ∀ a, f (θ a) ∈ (J.map f).radical := by
    intro a
    refine Ideal.mem_radical_of_pow_mem (m := e) ?_
    have h := Ideal.map_radical_le f (Ideal.mem_map_of_mem f (hmul a ch hch))
    rwa [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ hu] at h
  have hle : Ideal.span (Set.range θ) ≤ (J.map f).radical.comap f :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun a => Ideal.mem_comap.2 (hθ a))
  have hθχ : Ideal.span (Set.range χ) ≤ Ideal.span (Set.range θ) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hχ)
  exact Ideal.eq_top_of_isUnit_mem _ (hle (hθχ hch)) hu

end AbcNumberFields.ThetaHeights.Ring
