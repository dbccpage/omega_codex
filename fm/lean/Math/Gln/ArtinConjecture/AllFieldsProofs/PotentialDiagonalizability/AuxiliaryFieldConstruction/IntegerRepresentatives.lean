import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem reps (L : PField p) [FiniteDimensional ℚ_[p] L] : ∃ R : Finset (PadicAlgCl p),
    (∀ a ∈ R, a ∈ L ∧ ‖a‖ ≤ 1) ∧ ∀ α ∈ L, ‖α‖ ≤ 1 → ∃ a ∈ R, ‖α - a‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  let E : Submodule ℚ_[p] (PadicAlgCl p) := L.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[p] E := inferInstanceAs (FiniteDimensional ℚ_[p] L)
  haveI : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  have hK : IsCompact ((Subtype.val : E → PadicAlgCl p) '' Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).image continuous_subtype_val
  have hset : (Subtype.val : E → PadicAlgCl p) '' Metric.closedBall (0 : E) 1 = {y | y ∈ L ∧ ‖y‖ ≤ 1} := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, by simpa using hz⟩
    · rintro ⟨hy, hy1⟩; exact ⟨⟨y, hy⟩, by simpa using hy1, rfl⟩
  rw [hset] at hK
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨t, ht, hfin, hcov⟩ := hK.finite_cover_balls hp0
  refine ⟨hfin.toFinset, fun a ha => ht (hfin.mem_toFinset.1 ha), fun α hα hα1 => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.1 (hcov ⟨hα, hα1⟩)
  exact ⟨a, hfin.mem_toFinset.2 ha, by rw [Metric.mem_ball, dist_eq_norm] at hd; exact hd.le⟩

end ArtinAllFieldsProofs.TrinomialRootField
