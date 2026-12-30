import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistenceFunctionFields

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open IntermediateField Layers.SectionRiemann

theorem Genus.rank_regular {κ Φ : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field Φ] [Algebra κ Φ]
    {g : ℕ} (h : ProPGrothendieck.IsFunctionFieldOfGenus κ Φ g) : SectionsAndComplements.FunctionField₂.genus κ Φ = g := by
  obtain ⟨_, _, _, rfl⟩ := h
  have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rr (k := κ) (F := Φ) 0).2.1
  let f : SectionsAndComplements.FunctionField₂.regular κ Φ →ₗ[κ] Submodule.span κ (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.WW (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv κ Φ)) :=
    ((AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx κ Φ).liftKaehlerDifferential.restrictScalars κ).restrict fun ω hω =>
      Submodule.subset_span ((mem_regular_iff ω).1 hω)
  have := FiniteDimensional.of_injective f fun _ _ h =>
    Subtype.ext ((bijective_lift_dx κ Φ).1 (congrArg Subtype.val h))
  rw [gen_eq_finrank_regular, Module.finrank_eq_rank, SectionsAndComplements.FunctionField₂.genus]

theorem genus_of_hasGenus {k : Type} [Field k] [CharZero k] {D : FieldCurve k} {g : ℕ}
    (hg : D.HasGenus g) :
    SectionsAndComplements.FunctionField₂.genus (algebraicClosure k D.Ω) (adjoin (algebraicClosure k D.Ω) (D.F : Set D.Ω)) = g :=
  have : IsAlgClosed (algebraicClosure k D.Ω) := IsAlgClosure.isAlgClosed k
  Genus.rank_regular hg

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
