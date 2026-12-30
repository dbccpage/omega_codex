import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.HeckeBaseChange
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.PatchedLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
open Fam
set_option synthInstance.maxHeartbeats 200000

section
open IsLocalRing
variable {O T W U O' T' W' U' : Type} [CommRing O] [CommRing T] [CommRing W] [CommRing U] [CommRing O'] [CommRing T'] [CommRing W'] [CommRing U']
  [IsLocalRing T] [IsLocalRing U] [IsLocalRing T'] [IsLocalRing U']

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} {w : Basic} {Y : Z.Family B.toZ L U} {X : Z.Family B.toZ L T}
  {Y' : Z.Family B.toZ L' U'} {X' : Z.Family B.toZ L' T'} {e : U ≃+* T} {e' : U' ≃+* T'}

end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (M' : Model G' B)

theorem mem_forms (hF : Main.FamilyTheorems) :
    ∀ x ∈ M.X.pts, x.comp M.eW.toRingHom ∈ (M.lims hF).forms.pts ∧ (M.lims hF).forms.π (x.comp M.eW.toRingHom) = M.X.π x :=
  have := M.X.isLocalRing
  have : B.Over M.S.K.toSubgroup := M.setting.isOver fun _ h => M.S.K_le_kF h
  moved_pt M.moved _ (Multivectors.Germ.Partner.lims G.fam hF M.base M.fits.K M.fake (hF.f10_1 J _ _ c _ G.seed).1.2)

theorem scalars (hF : Main.FamilyTheorems) :
    CA.IsScalars (Main.CrystallineBoundaryPoints.ofO M.toMain) ((Tr.oW _).comp (Tr.toO M.toMain)) (algebraMap M.Y.𝕋 M.Y.𝕋W) M.cst :=
  have := M.e.isLocalRing
  have := M.X.isLocalRing
  (Tr.exists_ultralimitRing_equiv c).elim fun e he => scalars_move (Tr.scalars M.toMain hF Fam.Partner.moreF) M.eO M.e e M.eW M.extendedEquiv_algebraMap (eW_cst_eq_cst M he)
    (Main.CrystallineBoundaryPoints.e_ofO_eq_algebraMap _) fun o => Subtype.ext (by rw [he]; exact Main.LayerFamilies.CompletedScalarExtension.subtype_oW_eq_cstQ (M.eO o))

theorem exists_rel (hF : Main.FamilyTheorems) {l : ArtinGalois.Fam.DatumLiesOver G.D G'.D} {b} (bc : ArtinGalois.Fam.IsFamilyBaseChangeMap G'.fam G.fam l b) : ∃ j : M'.Y.𝕋W →+* M.Y.𝕋W, IsLocalHom j ∧
    (∀ t, j (algebraMap M'.Y.𝕋 _ t) = algebraMap M.Y.𝕋 _ (M.e.symm (b (M'.e t)))) ∧ (∀ w, j (M'.cst w) = M.cst w) ∧
    (M.lims hF).forms.Rel (M'.lims hF).forms j fun _ => Z.Form.IsBC := by
  obtain ⟨j, hj, -⟩ := Main.LayerFamilies.exists_isLinearExtensionOverW bc
  obtain ⟨e, he⟩ := Tr.exists_ultralimitRing_equiv c
  obtain ⟨k, loc, ek, r⟩ := rel_move (mem_forms M hF) (mem_forms M' hF) (Main.LayerFamilies.onOpen hF Fam.Partner.moreF bc hj M.fake M'.fake)
    (Main.LayerFamilies.CompletedScalarExtension.isLocalHom M.fake M'.X hj)
  refine ⟨k, loc, fun t => ek _ _ ?_, fun w => ek _ _ ?_, r⟩
  · exact (congrArg j (M'.extendedEquiv_algebraMap t)).trans ((hj.toW _).trans ((M.extendedEquiv_algebraMap _).trans (congrArg _ (M.e.apply_symm_apply _))).symm)
  · exact (congrArg j (eW_cst_eq_cst M' he w)).trans ((hj.const _).trans (eW_cst_eq_cst M he w).symm)

end ArtinSoluble.L.Crys.CrystallineJets
