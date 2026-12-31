import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Induction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.CentralTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Defs
noncomputable section
namespace ArtinSoluble.L
open Fam

theorem Fam.GalAux.spec_centre {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ A : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra ℤ_[p] Λ]
    [CommRing A] [CA.IsCNL A] [PComplete p A] [CharP A p] (f : Λ →+* A) [IsLocalHom f] {L : LimitField p} [D.B.Over L.toSubgroup] (h : L ≤ D.K)
    (S) [Fact (IsLevel L.toSubgroup S)] (x) : Edge.spec _ f (CentralTwist.centre D Λ h S x) = Edge.spec _ f x := by
  refine (Rep.Shear.twist_map _ f _ (η' := 1) (by simp) ((toCl_surjective _ _).forall.2 fun g => ?_) x).symm.trans (Rep.Shear.twist_one _ (fun _ => rfl) _)
  obtain ⟨a, ha⟩ := CentralTwist.dvd_of_toZMod (D.sqrtEps_spec.2.1 ⟨g, h g.2⟩)
  rw [CentralTwist.half_toCl, eq_add_of_sub_eq ha]; simp

namespace Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} (hV : Input M.setting V V₁) (std : V₁.IsStd)

instance isCNL_sliceRing_bar {p d : ℕ} [Fact p.Prime] (X : R.SliceRing p d) : CA.IsCNL X.Λbar :=
  have : CA.IsCNL X.Λ := {}
  CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective
instance isLocalHom_bar {p d : ℕ} [Fact p.Prime] (X : R.SliceRing p d) : IsLocalHom (Ideal.Quotient.mk X.𝔓) :=
  .of_surjective _ Ideal.Quotient.mk_surjective

end Model
end ArtinSoluble.L
