import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Linearisation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Axis.Algebra
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Axis.Induced
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {U U' : Type} [CommRing U] [CommRing U'] [IsLocalRing U]

variable {Y : Z.Family B.toZ L U} {X : Z.Family B.toZ L U'} {e : U ≃+* U'} (h : Moved Y X e)
include h

end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Fam.Tr
end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Model
open IsLocalRing Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

variable (hF : Main.FamilyTheorems)

include hF in
theorem lims : HasLims M.setting.B M.setting.basic M.family := by
  obtain ⟨π, is, unr⟩ := Tr.exists_seed M hF Fam.Partner.moreF Fam.Partner.descentsToralLevelZero₃
  obtain ⟨d, hd, k⟩ := ((spectralFunctionsAnalytic_of_familyTheorems B hF M.base _ _ _ _ G.fam M.S.K M.fits.K (M.setting.isOver fun _ h => M.S.K_le_kF h)).2 M.X M.fake).2 π is fun v _ => unr v
  refine M.moved.lims M.X.isLocalRing hd fun x m n => k x m n 0 fun v np h => (M.level.le h).elim (fun h => ?_) fun h => ?_
  · exact (Filter.Germ.coe_eq.1 ((Place.char_ofSeq (p := J.p) fun _ => v).symm.trans h)).mono fun _ e => (np e).elim
  · exact ((Cheb.isMoving_iff (v := fun _ => v)).1 (M.S.R_deep _ h).1 v.char).mono fun _ n => n.false.elim
include hF in
theorem interpolates : Interpolates M.setting.basic.weights M.family := 
  M.moved.interpolates ((spectralFunctionsAnalytic_of_familyTheorems B hF M.base _ _ _ _ G.fam M.S.K M.fits.K (M.setting.isOver fun _ h => M.S.K_le_kF h)).2 M.X M.fake).1

abbrev theta (V : Values M.setting.B M.setting.basic) (b : Bool) (S : Set (Place J.p)) [Fact (IsLevel M.setting.K.toSubgroup S)] :=
  V.Θ (M.lims hF).forms (br M.setting b) S

variable {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} {S : Set (Place J.p)} [Fact (IsLevel M.setting.K.toSubgroup S)]

theorem hasΘ (hV : V.Laws) (b : Bool) (hS : M.S.pR ⊆ S) : V.HasΘ (M.lims hF).forms (br M.setting b) S :=
  hV.hasΘ _ (M.interpolates hF) (M.exists_family.choose_spec.2.1.subset.trans hS) (isFix_branchCharacter _ b) (branchCharacter_mem _ b) (br_unramifiedOutside _ b S)

theorem exists_isAxis : ∃ β, Tr.Rings (algebraMap M.Y.𝕋 M.Y.𝕋W) M.cst M.Y.axis ((Tr.oW _).comp (Tr.toO M.toMain)) β ∧
    Tr.IsAxis (M.lims hF).forms β (algebraMap (Tr.coef c).WW _)
      ((Units.map (Iwasawa.mapCoeff _ ((Tr.oW _).comp (Tr.toO M.toMain))).toMonoidHom).comp M.psi) := by
  obtain ⟨e, he⟩ := Tr.exists_ultralimitRing_equiv c
  have k := (M.moved.cst e (Main.LayerFamilies.CompletedScalarExtension.cst G) fun x m w => (Main.LayerFamilies.CompletedScalarExtension.pt_cst M.fake m _).trans (he w)).2 M.cst M.exists_cst.choose_spec.2
  have eψ : ∀ g, (M.psi _).1 = _ := M.exists_psi.choose_spec.2
  refine (Tr.exists_rings M.toMain hF Fam.Partner.moreF he k).imp fun β r => ⟨r, M.moved.isAxis _ r _
    ((toCl_surjective _ _).forall.2 fun g => by rw [eψ]; exact M.ind_small g) fun y f x F a b => F.fin.elim fun n pw => ?_⟩
  exact Tr.axis_pt M hF Fam.Partner.moreF Fam.Partner.arch Fam.Partner.descentsToralLevelZero₃ f F.ofO pw F.mem x
    (fun t => (congrArg x ((M.extendedEquiv_algebraMap _).trans (congrArg _ (M.e.apply_symm_apply t)))).symm.trans (a _))
    (e.surjective.forall.2 fun w => (congrArg x (k w)).symm.trans ((b w).trans (he w).symm)) _ _ eψ

theorem truth (hV : Input M.setting V V₁) (b : Bool) (hS : M.S.pR ⊆ S) {A : Type} [CommRing A] [CA.IsCNL A] [PComplete J.p A]
    (j : M.Y.𝕋W →+* A) [IsLocalHom j] (a : Iwasawa M.Y.O M.S.W →+* A) [IsLocalHom a] (e : ∀ t, j (algebraMap _ _ t) = a (M.Y.axis t)) :
    Sim _ (fun t => induce M.setting.B (j.comp M.cst) (rotationKernelField_le M.setting) ((Units.map a.toMonoidHom).comp M.psi)
        (fun g u => M.exists_psi.choose_spec.1 g (isUnit_of_map_unit a _ (by rw [map_sub, map_one]; exact u)))
        (V₁.Θ₁ (RotationKernelField M.setting) ⟨c.Ep⟩ (Ch.res (br M.setting b) (rotationKernelField_le _)) S t))
      fun t => Edge.spec _ j (M.theta hF V b S t) := by
  obtain ⟨β, r, h⟩ := M.exists_isAxis hF
  have := r.isLocalHom
  obtain ⟨f, _, ek, ej, ea⟩ := r.factor (p := J.p) j a e
  exact Tr.sim_spec f (h.sim hV (fun b _ _ => M.hasΘ hF hV.laws b) b hS) ek ej fun _ => ea _

theorem prim (hV : Input M.setting V V₁) : Prim M.setting V (M.lims hF).forms := by
  obtain ⟨β, r, h⟩ := M.exists_isAxis hF
  have := r.isLocalHom
  exact h.prim hV fun b _ _ => M.hasΘ hF hV.laws b

end ArtinSoluble.L.Model
