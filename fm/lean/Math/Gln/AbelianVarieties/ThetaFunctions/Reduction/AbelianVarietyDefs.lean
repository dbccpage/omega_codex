import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five

open CategoryTheory AlgebraicGeometry MonObj

structure AbVar (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbVar.grp AbVar.proper AbVar.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AbVar F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AbVar.Pts (A : AbVar F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def Moves {A : AbVar F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.Pts i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def res {k M : Fld} (h : k ≤ M) : Gal M →* Gal k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end Five
