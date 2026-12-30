import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.HermiteFiniteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Ramification

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open IntermediateField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)

theorem finite_open_subgroups_index_le_hermite (k : Type) [Field k] [NumberField k] (S : Finset ℕ) (B : ℕ) :
    {W : Subgroup (AbsGaloisGroup₂ k) | IsOpen (W : Set (AbsGaloisGroup₂ k)) ∧ W.index ≤ B ∧ inertiaElementsOver k {p | p ∉ S} ⊆ W}.Finite := by
  refine ((finite_extensions_fixed_by_inertia (k := k) (A := Kb k) S B).image fun M => M.fixingSubgroup).subset ?_
  rintro W ⟨h1, h2, h3⟩
  obtain ⟨a1, a2, a3⟩ := fixingSubgroup_fixedField_finrank_eq_index W h1
  exact ⟨fixedField W, ⟨a2, a3 ▸ h2, fun p hp j σ b1 b2 z hz =>
    (mem_fixedField_iff _ z).1 hz σ (h3 ⟨p, hp, j, b1, b2⟩)⟩, a1⟩

theorem hermiteBoundedIndexSubgroup_holds : HermiteBoundedIndexSubgroup := by
  intro k _ _ S B
  have hF := finite_open_subgroups_index_le_hermite k S B
  refine ⟨sInf {W : Subgroup (AbsGaloisGroup₂ k) | IsOpen (W : Set (AbsGaloisGroup₂ k)) ∧ W.index ≤ B ∧ inertiaElementsOver k {p | p ∉ S} ⊆ W},
    ⟨fun x hx g => ?_⟩, ?_, fun σ hσ => ?_, fun W h1 h2 h3 => sInf_le ⟨h1, h2, h3⟩⟩
  · rw [Subgroup.mem_sInf] at hx ⊢
    rintro W ⟨h1, h2, h3⟩
    refine hx (W.comap (MulAut.conj g).toMonoidHom) ⟨?_, ?_, ?_⟩
    · exact h1.preimage (f := fun y : AbsGaloisGroup₂ k => g * y * g⁻¹) (by fun_prop)
    · rw [Subgroup.index_comap_of_surjective _ (MulAut.conj g).surjective]; exact h2
    · rintro σ ⟨p, hp, j, b1, b2⟩
      exact h3 ⟨p, hp, _, b1, actsAsResiduePow_conj g b2⟩
  · rw [Subgroup.coe_sInf]
    exact hF.isOpen_biInter fun W hW => hW.1
  · rw [SetLike.mem_coe, Subgroup.mem_sInf]
    exact fun W hW => hW.2.2 hσ

end AbsoluteGrothendieck.FrobeniusInertiaGalois
