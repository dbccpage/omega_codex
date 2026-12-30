import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles.AdeleQuotientDimension

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finrank_weilForms_eq_dim_sub_deg_add_genus_sub_one {γ : ℤ} (hγ : IsRiemannGenus k F γ) (D : Dv k F) : FiniteDimensional k (WeilFormsOfDivisor D) ∧
    (Module.finrank k (WeilFormsOfDivisor D) : ℤ) = dm k (LL D) - deg D + γ - 1 := by
  have hO : WeilFormsOfDivisor D = (ad_W D).dualAnnihilator := by
    ext ω
    rw [ad_W, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
      Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun α hα => h1 α hα, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact h2 _ f fun _ => rfl
    · rintro ⟨h1, h2⟩
      refine ⟨fun α hα => h1 α hα, fun α f hf => h2 α ⟨f, ?_⟩⟩
      exact Subtype.ext (funext fun V => (hf V).symm)
  obtain ⟨hf, hr⟩ := ad_main hγ D
  have := hf
  rw [hO]
  let e := Submodule.dualQuotEquivDualAnnihilator (ad_W D)
  refine ⟨LinearEquiv.finiteDimensional e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, hr]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
