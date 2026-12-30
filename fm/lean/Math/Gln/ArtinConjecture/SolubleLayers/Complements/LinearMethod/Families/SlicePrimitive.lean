import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Slice
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.SliceConjugation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Main.LayerFamilies

end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Model
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (hF : Main.FamilyTheorems)
  {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete J.p Λ]
  {𝒯 : Tower M.setting Λ} {s : G.fam.HeckeRingScalarExtension →+* Λ} {Q : Set (Λ →+* Ultra ℂ_[J.p])} (h : G.IsPushedForwardFamily (S := M.S) (𝒯.fam _ (Z.reached_K _)) s Q)
  (j : M.Y.𝕋W →+* Λ) [IsLocalHom j] (e : j.comp M.eW.symm.toRingHom = s)
include h e hF

theorem rel_slice : (𝒯.forms (Z.reached_K _)).Rel (M.lims hF).forms j fun _ π => π.IsConj 1 := by
  have hM := Fam.Partner.moreF
  refine M.moved.rel _ j e (h.level.trans M.level.symm) fun x m => ?_
  have mem : x.comp s ∈ M.X.pts := M.fake.pts.ge ((h.pts x).1 m.1).2
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := h.forms x m.1
  obtain ⟨χ', y', Fs', ext', ap', is'⟩ := M.fake.forms _ mem
  obtain rfl : y = y' := RingHom.ext fun t => (ArtinGalois.Fam.cstQ J.p).injective ((ext.1 t).symm.trans (ext'.1 t))
  refine ⟨mem, ?_⟩
  filter_upwards [is, is', Main.LayerFamilies.appr_unique hF hM ap' ap (is'.mono fun _ a => (Main.LayerFamilies.euler_sat hM a).2.1)
    (is.mono fun _ a => (Main.LayerFamilies.euler_sat hM a).2.1)] with n a b c
  exact Tr.conj_of_sat hM a b c

theorem spec_theta (hV : V.Laws) (b : Bool) {S : Set (Place J.p)} [Fact (IsLevel M.setting.K.toSubgroup S)] (hS : M.S.pR ⊆ S) (t : Bool) :
    Edge.spec _ j (M.theta hF V b S t) = V.Θ (𝒯.forms (Z.reached_K _)) (br M.setting b) S t :=
  (M.hasΘ hF hV b hS).spec_eq hV (𝒯.hasΘ (Z.reached_K _) hV b hS) j (M.rel_slice hF h j e) t

theorem prim_slice (hV : Input M.setting V V₁) : Prim M.setting V (𝒯.forms (Z.reached_K _)) := fun S 𝓛 a b c d => by
  obtain ⟨T, i, le, dj, gd, k⟩ := M.prim hF hV S 𝓛 a b c d
  refine ⟨T, i, le, dj, gd, fun x t => ?_⟩
  rw [← M.spec_theta hF h j e hV.laws x (b.trans le)]
  exact (through_spec j).2 (k x t)

end ArtinSoluble.L.Model
