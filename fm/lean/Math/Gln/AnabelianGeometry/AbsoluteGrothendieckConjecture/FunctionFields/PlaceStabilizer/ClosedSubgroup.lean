import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.FiniteLevel

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

open Topology

variable {M : Type} [Field M] [Algebra F M] [IsGalois F M]

theorem open_eval (z : M) (Q : M → Prop) : IsOpen {σ : M ≃ₐ[F] M | Q (σ z)} := by
  rw [isOpen_iff_mem_nhds]
  intro σ0 hσ0
  rw [← map_mul_left_nhds_one σ0, Filter.mem_map, InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois]
  refine ⟨FiniteGaloisIntermediateField.adjoin F {z}, fun τ hτ => ?_⟩
  have hz : τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z
    (FiniteGaloisIntermediateField.subset_adjoin F {z} rfl)
  change Q ((σ0 * τ) z)
  change Q (σ0 (τ z))
  rw [hz]; exact hσ0

theorem isClosed_setOf_algEquiv_apply (z : M) (Q : M → Prop) : IsClosed {σ : M ≃ₐ[F] M | Q (σ z)} := by
  rw [← isOpen_compl_iff]
  exact open_eval z (fun w => ¬ Q w)

variable [Algebra k M] [IsScalarTower k F M]

theorem isClosed_stabilisesValuationRing (O : ValuationSubring M) : IsClosed {σ : M ≃ₐ[F] M | stabilisesValuationRing O σ} := by
  have : {σ : M ≃ₐ[F] M | stabilisesValuationRing O σ} = ⋂ z : M, {σ : M ≃ₐ[F] M | (z ∈ O ↔ σ z ∈ O)} := by
    ext σ; simp [stabilisesValuationRing]
  rw [this]
  exact isClosed_iInter fun z => isClosed_setOf_algEquiv_apply z (fun w => z ∈ O ↔ w ∈ O)

theorem closed_acts (O : ValuationSubring M) (s : M) (c : k) :
    IsClosed {σ : M ≃ₐ[F] M | actsByConstant O σ s c} :=
  isClosed_setOf_algEquiv_apply s (fun w => congruentToConstant O (w / s) c)

def valuationRingStabiliser (O : ValuationSubring M) : Subgroup (M ≃ₐ[F] M) where
  carrier := {σ | stabilisesValuationRing O σ}
  mul_mem' ha hb := stabilisesValuationRing_mul ha hb
  one_mem' _ := Iff.rfl
  inv_mem' ha := stabilisesValuationRing_inv ha

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
