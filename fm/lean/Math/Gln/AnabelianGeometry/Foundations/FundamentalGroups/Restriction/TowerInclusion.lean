import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace PlacesAboveRestriction

open B FrattiniFrame TowerRestriction

theorem exists_over {F F' : Type} [Field F] [Field F'] [Algebra F F'] (Q : ValuationSubring F) :
    ∃ V : ValuationSubring F', V.comap (algebraMap F F') = Q := by
  obtain ⟨V, hV⟩ := (LocalSubring.map (algebraMap F F') Q.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ Q, algebraMap F F' x ∈ V := fun x hx => hle ⟨x, hx, rfl⟩
  refine ⟨V, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, himg x⟩
  by_contra hxQ
  have hx0 : x ≠ 0 := fun h => hxQ (h ▸ Q.zero_mem)
  have hinv : x⁻¹ ∈ Q := (Q.mem_or_inv_mem x).resolve_left hxQ
  let y : (LocalSubring.map (algebraMap F F') Q.toLocalSubring).toSubring :=
    ⟨algebraMap F F' x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F F' x, hx⟩, Subtype.ext ?_⟩
    change algebraMap F F' x⁻¹ * algebraMap F F' x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hu' : IsUnit y := hloc.map_nonunit y hu
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
  obtain ⟨w, hw, hwz⟩ := z.2
  have : algebraMap F F' x⁻¹ * algebraMap F F' w = 1 := by
    have := congrArg Subtype.val hz
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [hwz]; exact this
  rw [← map_mul, ← map_one (algebraMap F F')] at this
  have h2 := (algebraMap F F').injective this
  have : w = x := by
    field_simp at h2; exact h2
  exact hxQ (this ▸ hw)

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem mono (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (hS : S₀ ⊆ S₁) :
    twT k L A l S₀ ≤ twT k L A l S₁ := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, fun W hW hk hn => E.2.2.2.2 W hW hk
    (fun ⟨V, hV, hc⟩ => hn ⟨V, hS hV, hc⟩)⟩ le_rfl

abbrev inc (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (hS : S₀ ⊆ S₁) :
    twT k L A l S₀ →ₐ[L] twT k L A l S₁ :=
  IntermediateField.inclusion (mono l hS)

theorem above_iff (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (hS : S₀ ⊆ S₁) (W₁ : towerPlace k L A l S₁)
    (W₀ : towerPlace k L A l S₀) :
    Above k L A l W₁ W₀ ↔ ∀ y, inc l hS y ∈ W₁.1 ↔ y ∈ W₀.1 := by
  constructor
  · intro H y
    exact H y (inc l hS y) (IntermediateField.coe_inclusion (mono l hS) y)
  · intro H y y' hy
    have : y' = inc l hS y :=
      Subtype.ext (hy.trans (IntermediateField.coe_inclusion (mono l hS) y).symm)
    subst this
    exact H y

theorem res_apply (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (hS : S₀ ⊆ S₁)
    {si : towerGaloisGroup₂ k L A l S₁} {ta : towerGaloisGroup₂ k L A l S₀} (h : IsRes l si ta) (y : twT k L A l S₀) :
    inc l hS (ta y) = si (inc l hS y) :=
  Subtype.ext ((IntermediateField.coe_inclusion (mono l hS) (ta y)).trans
    (h y (inc l hS y) (IntermediateField.coe_inclusion (mono l hS) y)))

end PlacesAboveRestriction
end G
end PadicSections
