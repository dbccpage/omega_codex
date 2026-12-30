import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors.RiemannInequality

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem poleDivisorDegree_holds₂ : PoleDivisorDegree k F := fun f hf => by
  obtain ⟨h1, h2⟩ := finrank_eq_deg_poleDivisor hf
  exact ⟨h1, h2.trans (deg_poleDivisor f)⟩

theorem riemann : ∃ γ : ℤ, IsRiemannGenus k F γ := by
  obtain ⟨c, hc⟩ := deg_add_one_sub_dim_bounded (k := k) (F := F)
  obtain ⟨g, ⟨D0, hD0⟩, hg⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : Dv k F, z = deg D + 1 - dm k (LL D))
    ⟨c, fun z ⟨D, hD⟩ => hD ▸ hc D⟩ ⟨_, 0, rfl⟩
  refine ⟨g, fun D => ?_, D0, ?_⟩
  · have := hg _ ⟨D, rfl⟩; linarith
  · linarith

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
