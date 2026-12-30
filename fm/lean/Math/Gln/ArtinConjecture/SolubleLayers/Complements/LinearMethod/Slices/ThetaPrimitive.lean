import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.SlicePrimitive
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (hF : Main.FamilyTheorems)

variable {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} {S : Set (Place J.p)} [Fact (IsLevel M.setting.K.toSubgroup S)]

theorem Slices.theta_eq (s : M.Slices) (hV : V.Laws) (hS : M.S.pR ⊆ S) (b t : Bool) :
    Edge.spec _ s.cut₀.f (M.theta hF V b S t) = s.𝒯.Θ (Z.reached_K _) V b S t := M.spec_theta hF s.fake _ s.comp_eq hV b hS t

include hF in
theorem Slices.prim (s : M.Slices) (hV : Input M.setting V V₁) : Prim M.setting V (s.𝒯.forms (Z.reached_K _)) :=
  M.prim_slice hF s.fake _ s.comp_eq hV

end ArtinSoluble.L.Model
