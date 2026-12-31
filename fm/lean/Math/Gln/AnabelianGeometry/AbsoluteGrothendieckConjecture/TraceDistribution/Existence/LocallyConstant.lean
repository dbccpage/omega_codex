import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Statements

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem locallyConstantFactorsThroughCosets_holds : locallyConstantFactorsThroughCosets p := by
  intro F _ _ _ _ _ _ f
  have hfin : (Set.range f).Finite := f.range_finite
  have key : ∀ v : ℂ_[p], ∃ V ∈ nhds (1 : F), {x | f x = v} * V ⊆ {x | f x = v} := fun v =>
    compact_open_separated_mul_right (f.2.isClosed_fiber v).isCompact (f.2.isOpen_fiber v)
      subset_rfl
  choose V hV hVs using key
  have hU : (⋂ v ∈ Set.range f, V v) ∈ nhds (1 : F) :=
    (Filter.biInter_mem hfin).2 fun v _ => hV v
  obtain ⟨U, hUs, hUo, h1U⟩ := mem_nhds_iff.1 hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  refine ⟨H.toSubgroup, H.isOpen', H.isNormal', fun x y hxy => ?_⟩
  have hmem : x⁻¹ * y ∈ V (f x) := by
    have h2 : x⁻¹ * y ∈ U := hH hxy
    exact Set.mem_iInter₂.1 (hUs h2) (f x) ⟨x, rfl⟩
  have h3 : x * (x⁻¹ * y) ∈ {z | f z = f x} :=
    hVs (f x) (Set.mul_mem_mul (show x ∈ {z | f z = f x} from rfl) hmem)
  rw [mul_inv_cancel_left] at h3
  exact h3.symm

end
end AbsoluteGrothendieck.SecondMomentModules.T1
