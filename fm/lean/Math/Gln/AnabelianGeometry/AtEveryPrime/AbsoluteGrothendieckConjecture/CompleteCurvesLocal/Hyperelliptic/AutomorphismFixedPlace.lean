import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.OddOrderFixedPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RationalSubfieldAutomorphisms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField

noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem hyperelliptic_exists_place_fixed_by_sq (σ : M ≃ₐ[k] M) {u : M} (h2 : Module.finrank k⟮u⟯ M = 2)
    (hσ : ∀ z ∈ k⟮u⟯, σ z ∈ k⟮u⟯) : ∃ V : Place k M, ∀ z : M, z ∈ V.1 ↔ σ (σ z) ∈ V.1 := by
  have hu := IntermediateField.mem_adjoin_simple_self k u
  by_cases h1 : ∃ P : Place k M, u ∉ P.1 ∧ σ u ∉ P.1
  · obtain ⟨P, a, b⟩ := h1
    exact hy_key2_atEveryPrime σ h2 (hσ u hu) a b
  have h1' : ∀ P : Place k M, u ∉ P.1 → σ u ∈ P.1 := fun P a => by_contra fun b => h1 ⟨P, a, b⟩
  have hf : ∀ P : Place k M, σ u - u ∈ P.1 → u ∈ P.1 := fun P a => by_contra fun b => b (by
    have h := sub_mem (h1' P b) a
    rwa [sub_sub_cancel] at h)
  have hnc : ∀ c : k, σ u - u ≠ algebraMap k M c := fun c hc => by
    obtain ⟨c', hc'⟩ := const_of_regular (f := u) fun P => (mem_iff_ord P u).mp (hf P (hc ▸ P.2.1 c))
    exact ne_algebraMap_of_finrank_eq_two h2 c' hc'
  obtain ⟨P, hP⟩ : ∃ P : Place k M, 1 ≤ ord P (σ u - u) := by
    by_contra h
    obtain ⟨c, hc⟩ := const_of_regular (f := (σ u - u)⁻¹) fun P => by
      have := not_le.mp fun a => h ⟨P, a⟩
      rw [ord_inv]; omega
    exact hnc c⁻¹ (by rw [map_inv₀, ← hc, inv_inv])
  have huP := hf P ((mem_iff_ord P _).mpr (by omega))
  obtain ⟨c, hc⟩ := ord_value P one_ne_zero (ord_one P) (Or.inr ((mem_iff_ord P u).mp huP))
  rw [← Algebra.algebraMap_eq_smul_one, zero_add] at hc
  have hw : u - algebraMap k M c ≠ 0 := sub_ne_zero.mpr (ne_algebraMap_of_finrank_eq_two h2 c)
  have hc1 := hc.resolve_left hw
  have hm : (u - algebraMap k M c)⁻¹ ∈ k⟮u⟯ := inv_mem (sub_mem hu (IntermediateField.algebraMap_mem _ c))
  have he : k⟮(u - algebraMap k M c)⁻¹⟯ = k⟮u⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hm) (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    have h := add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k (u - algebraMap k M c)⁻¹))
      (IntermediateField.algebraMap_mem _ c)
    rwa [inv_inv, sub_add_cancel] at h
  have e : σ (u - algebraMap k M c) = (u - algebraMap k M c) + (σ u - u) := by
    rw [map_sub, σ.commutes]; ring
  have h5 : 1 ≤ ord P (σ (u - algebraMap k M c)) := by
    have h := ord_add_ge P (Or.inr hc1) (Or.inr hP)
    rw [← e] at h
    exact h.resolve_left ((map_ne_zero σ).mpr hw)
  refine hy_key2_atEveryPrime σ (t := (u - algebraMap k M c)⁻¹) (P := P) (by rw [he]; exact h2) (by rw [he]; exact hσ _ hm) ?_ ?_
  · rw [mem_iff_ord, ord_inv]; omega
  · rw [map_inv₀, mem_iff_ord, ord_inv]; omega

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.HyperellipticCase
