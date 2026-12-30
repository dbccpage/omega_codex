import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Betti
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Kummer
import Gln.AnabelianGeometry.PadicSection.Covers.GenericFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {g : ℕ} (hY : X.IsEtale Y)
include hY

open Covers.GenericFibre in
theorem exists_geometricGenus_eq : ∃ g : ℕ, geometricGenus X Y = g := by
  have := hY.finite
  obtain ⟨_, _, _⟩ := AnabelianReciprocityLaw.Layers.SectionRiemann.exists_algebra_ratFunc (isCurve_sup_geometric Y)
  exact ⟨_, (geometricGenus_eq Y).trans (genus_eq_gen _ _)⟩

variable (hg : geometricGenus X Y = g)
include hg

open Covers.GenericFibre in
theorem rank_cohomology : Module.rank ℚ_[p] (X.cohomology p (Y ⊔ X.geometric)) = (2 * g : ℕ) :=
  have := hY.finite
  Betti.rank_cohomology_of_isCurve AnabelianReciprocityLaw.section_riemannExistence (isCurve_sup_geometric Y)
    ((geometricGenus_eq Y).symm.trans hg) (isPlace_comap _)

theorem finrank_invariants_le {γ : X.Galois} (hγ : γ ∈ X.geometric.fixingSubgroup)
    (hγY : ∀ f ∈ Y, γ f ∈ Y) (ho : ∀ i : ℕ, 0 < i → i < 5 → γ ^ i ∉ Y.fixingSubgroup)
    (N : Submodule ℚ_[p] (X.cohomology p (Y ⊔ X.geometric))) (hN : ∀ c ∈ N, conjugation X γ c.1 = c.1) :
    5 * Module.finrank ℚ_[p] N ≤ 2 * g + 8 := by
  have := hY.finite
  obtain ⟨B, hle, hB⟩ := Betti.exists_quotient hγ hγY
  obtain ⟨g₀, hg₀⟩ := exists_geometricGenus_eq (hY.of_le hle)
  have hi : Y.fixingSubgroup.relIndex (B ⊔ X.geometric).fixingSubgroup ≠ 0 := fun h =>
    Module.finrank_pos.ne' (Y.finrank_eq_fixingSubgroup_index.trans
      (Subgroup.index_eq_zero_of_relIndex_eq_zero h))
  have hdegree : 5 ≤ Y.fixingSubgroup.relIndex (B ⊔ X.geometric).fixingSubgroup := by
    obtain ⟨i, h₀, h₁, h₂⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hi
      (hB.ge (Subgroup.mem_sup_left (Subgroup.mem_zpowers γ)))
    exact (not_lt.1 fun h => ho i h₀ h h₂.1).trans h₁
  have hrank : Module.finrank ℚ_[p] N ≤ 2 * g₀ := by
    refine Module.finrank_le_of_rank_le ((Betti.rank_invariants_le (sup_le_sup_right hle _) ?_ ?_ N
      fun c hc σ hσ => congrFun (?_ : conjugation X σ c.1 = c.1)).trans_eq
        (rank_cohomology (hY.of_le hle) hg₀))
    · exact hB.trans_le (sup_le (Subgroup.zpowers_le.2
        (Betti.mem_normalizer (apply_mem_sup_geometric hγY))) Subgroup.le_normalizer)
    · rw [IntermediateField.fixingSubgroup_sup (K := Y)]
      exact Subgroup.relIndex_inf_ne_zero hi
        ((Subgroup.relIndex_eq_one.2 (le_iff_fixingSubgroup_le.1 le_sup_right)).trans_ne one_ne_zero)
    · have : (B ⊔ X.geometric).fixingSubgroup ≤
          (MulAction.stabilizer _ c.1).comap (conjugation X).toHomUnits :=
        hB.trans_le (sup_le (Subgroup.zpowers_le.2 (hN c hc)) fun τ hτ => conjugation_eq_self hτ c.2)
      exact this hσ
  have hurwitz := Covers.hurwitzStep p X B Y g₀ g hle hY hg₀ hg
  rcases Nat.eq_zero_or_pos g₀ with rfl | h
  · omega
  · zify at hdegree hrank h ⊢
    nlinarith

end MainClauses.AnabelianReciprocity.PadicSection.Forms
