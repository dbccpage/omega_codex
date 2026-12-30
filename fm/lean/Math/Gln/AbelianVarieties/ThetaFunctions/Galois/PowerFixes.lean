import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five.AlgebraicClosureGalois

variable {p : ℕ} [Fact p.Prime]

instance isAlgClosure_algebraicNumbers₂ : IsAlgClosure ℚ Qb := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance isGalois_algebraicNumbers : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb

noncomputable def toAlg : RingAut Qb →* (Qb ≃ₐ[ℚ] Qb) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_res (S : Finset Qb) : ∃ (L : Fld) (_ : FiniteDimensional ℚ L)
    (r : RingAut Qb →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : Qb) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set Qb)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp toAlg,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set Qb) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_pow_fix (S : Finset Qb) (g : RingAut Qb) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_res S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end Five.AlgebraicClosureGalois
