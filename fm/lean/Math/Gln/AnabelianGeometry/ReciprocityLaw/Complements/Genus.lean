import Gln.AnabelianGeometry.ReciprocityLaw.Complements.GenusConstants
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FieldOfCurve

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open AlgebraicGeometry Schemes IntermediateField

theorem genus_eq {k : Type} [Field k] [CharZero k] (C : SmoothCurve k) [IsProper C.X.hom]
    {D : FieldCurve k} (G : GenericPoint C.X D) : SectionsAndComplements.genus C.X =
      SectionsAndComplements.FunctionField₂.genus (algebraicClosure k D.Ω) (adjoin (algebraicClosure k D.Ω) (D.F : Set D.Ω)) := by
  have := G.isPreimmersion
  have := G.isDominant
  obtain ⟨G', -⟩ := Compare.exists_generic C.isSmoothCurve G.η G.comp_hom
  let Φ := adjoin (algebraicClosure k D.Ω) (D.F : Set D.Ω)
  let := ((algebraMap D.F D.Ω).codRestrict Φ fun x => subset_adjoin _ _ x.2).toAlgebra
  have : IsScalarTower k D.F Φ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout k (algebraicClosure k D.Ω) D.F Φ := by
    refine Genus.isPushout_of_adjoin D.constants (lift_injective _ ?_)
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    exact congrArg (adjoin _) (Subtype.range_coe (s := (D.F : Set D.Ω)))
  exact Genus.genus_eq_baseChange (algebraicClosure k D.Ω) Φ G'

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
