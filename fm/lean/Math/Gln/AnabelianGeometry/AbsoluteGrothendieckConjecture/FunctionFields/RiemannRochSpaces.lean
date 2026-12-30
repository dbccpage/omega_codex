import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems.BaseDivisorDegree

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem f1 : RiemannRochSpaceBounds k F := by
  intro A
  refine ⟨dim_riemannRoch_add_single_le A, fun h => Set.eq_singleton_iff_unique_mem.mpr ⟨Or.inl rfl, fun f hf => ?_⟩, fun h1 h2 => ?_, exists_adjoin_eq_top_of_deg_add_one_le_dim⟩
  · by_contra h0
    have h2 := (dim_riemannRoch_pos_iff A).mpr ⟨f, h0, hf.resolve_left h0⟩
    rw [dim_riemannRoch_eq_zero_of_deg_neg h] at h2
    exact lt_irrefl _ h2
  · obtain ⟨u, ht, hu⟩ := exists_transcendental_finrank_le_deg_of_two_le_dim h2
    have := (poleDivisorDegree_holds₂ u ht).1
    have h5 : 0 < Module.finrank k⟮u⟯ F := Module.finrank_pos
    exact ⟨u, IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
