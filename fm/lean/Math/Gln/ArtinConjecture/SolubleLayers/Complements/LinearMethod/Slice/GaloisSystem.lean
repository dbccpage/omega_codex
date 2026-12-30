import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.GaloisSlices
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.ThetaPrimitive
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.GaloisSystems
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model.Slices
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B} (s : M.Slices) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} (hV : Input M.setting V V₁) (std : V₁.IsStd)
include hF hV std

theorem galSys (b : Bool) : Nonempty (GalSys M.setting s.X₀.V b fun T h t =>
    Edge.spec _ (Ideal.Quotient.mk s.X₀.𝔓) ((SliceTheory.Meas.of s.𝒯 V).Θ t b .K ⟨T, h.out⟩)) :=
  (M.galSys_cut hF hV std s.cut₀ b).map fun X => X.congr fun S _ h t => by
    refine (GalAux.spec_centre (D := M.setting) (Ideal.Quotient.mk s.X₀.𝔓) le_rfl S (s.𝒯.Θ (Z.reached_K _) V b S t)).trans ?_
    rw [← s.theta_eq hF hV.laws h]
    exact Edge.map_map _ _ _ _ (Edge.isHom_id _) _

theorem isTrue (h : (SliceTheory.Meas.of s.𝒯 V).Laws) : (SliceTheory.Meas.of s.𝒯 V).IsTrue := h.isTrue fun b => (s.galSys hF hV std b).some.isGalois

end ArtinSoluble.L.Model.Slices
