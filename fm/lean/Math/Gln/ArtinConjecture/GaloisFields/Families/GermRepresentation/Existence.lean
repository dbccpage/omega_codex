import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticCharacterExt
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermSequence
open ArtinGalois.Fam (Coef)

def oEp {B : ArtinGalois.Fam.Base} (c : Coef B) : c.O →+* c.Ep where
  toFun o := ⟨o.1, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem origin_point_eq_aug_axis {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} (hF : FamilyTheorems) (G : Ground Δ c)
    {x : G.fam.TT →+* DworkFamily.St.Ql B.p} (hx : G.fam.LiesOverAnchor x) (t : G.fam.TT) :
    x t = ((ArtinSoluble.Iwasawa.aug c.O G.A.Wax (G.axis.α t) : c.O) : DworkFamily.St.Ql B.p) := by
  have ho : G.fam.χ0.IsOrigin := (((hF.f10_1 B G.D G.A c G.φ0 G.seed).2 G.𝔊 G.fam.can).2 G.fam).1
  let e1 : G.A.AxisIwasawaAlgebra c →+* DworkFamily.St.Ql B.p := (ArtinGalois.Fam.Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O G.A.Wax).toRingHom
  have he : G.A.EvI 1 e1 := ⟨fun o => by simp [e1], fun g => by simp [e1]⟩
  obtain ⟨χ, hμ, ha, ha'⟩ := G.axis.cl 1 e1 G.φ0 IsOfFinOrder.one he G.seed.2.2.2
  have hχ : χ = G.fam.χ0 := ArtinGaloisProofs.F8R_S.arith_ext (by rw [hμ, ho.1]; rfl) (by rw [ha.2.2.2.1, ho.2])
  subst hχ
  have h := ArtinGaloisProofs.AnchorFamilyExistence.lim_unique ha'.2.1 G.fam.hx0.1.2
  have hx' : G.fam.LiesOverAnchor (e1.comp G.axis.α) := by
    refine RingHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := G.fam.surj a
    exact RingHom.congr_fun h b
  have := (hF.f9_2b B G.D c G.𝔊 G.φ0 G.fam ho).2.1.unique hx hx'
  rw [this]; rfl

theorem origin_eq {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}
    (M : G.Model Bz) (t : M.Y.𝕋) :
    ArtinSoluble.Iwasawa.aug c.O G.A.Wax (G.axis.α (M.e t)) = M.eO (M.Y.origin t) := by
  rw [← M.axis t, ArtinSoluble.Iwasawa.aug_push, ArtinSoluble.Iwasawa.aug_mapCoeff]
  rfl

theorem jet_origin (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (A : Type) [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (ArtinGalois.JG.GermOf U V).O →ₐ[U.S.E] A) (hπ : Function.Surjective π) (t : U.M.Y.𝕋) :
    IsLocalRing.residue A (π (V.j (V.g (U.M.e t)))) =
      IsLocalRing.residue A (algebraMap U.S.E A
        (IntermediateField.inclusion U.hcS (oEp U.c (U.M.eO (U.M.Y.origin t))))) := by
  obtain ⟨x, hx, hg⟩ := V.toGerm
  set f : MvPowerSeries (Fin U.Gr.D.r) U.c.Ep := V.g (U.M.e t)
  have h1 : MvPowerSeries.constantCoeff f = oEp U.c (U.M.eO (U.M.Y.origin t)) := Subtype.ext (by
    rw [hg.2.2.2 (U.M.e t), origin_point_eq_aug_axis U.hF U.Gr hx, origin_eq]; rfl)
  let P : MvPowerSeries U.Δ.d11.gs U.S.E →+* A := π.toRingHom
  have hP : ∀ a, algebraMap U.S.E A a = P (MvPowerSeries.C a) := fun a => (π.commutes a).symm
  rw [← h1, show π (V.j (V.g (U.M.e t))) = P (V.j f) from rfl, hP, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ← map_sub]
  haveI : IsLocalHom P := IsLocalHom.of_surjective _ hπ
  haveI := V.hLocal
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  have h2 : IsUnit (V.j f - MvPowerSeries.C (IntermediateField.inclusion U.hcS (MvPowerSeries.constantCoeff f))) :=
    isUnit_of_map_unit P _ hu
  rw [← V.scal, ← map_sub] at h2
  have h3 := (isUnit_of_map_unit V.j _ h2).map MvPowerSeries.constantCoeff
  simp at h3

def readSeq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {H : Subgroup (ArtinSoluble.𝔾 p)} (r : ArtinSoluble.MatRep H (ZMod p) A)
    (s : ℕ → G) : GL (Fin p) A :=
  if h : ArtinSoluble.ofSeq p s ∈ H then
    Units.map ((Matrix.reindexAlgEquiv ℕ A (ZMod.finEquiv p).toEquiv.symm).toMonoidHom) (r.toHomUnits ⟨_, h⟩)
  else 1

theorem readSeq_apply {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {H : Subgroup (ArtinSoluble.𝔾 p)}
    (r : ArtinSoluble.MatRep H (ZMod p) A) (s : ℕ → G) (h : ArtinSoluble.ofSeq p s ∈ H) :
    (readSeq r s).val = Matrix.of (fun a b : Fin p => r ⟨_, h⟩ (a : ℕ) (b : ℕ)) := by
  ext a b
  have key : ∀ i : Fin p, ZMod.finEquiv p i = ((i : ℕ) : ZMod p) := fun i => by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    exact (Fin.cast_val_eq_self i).symm
  simp [readSeq, h, key]

end ArtinGaloisProofs.GermSequence

open ArtinGaloisProofs.GermSequence in
theorem ArtinGalois.JG.impAt_ex_holds : ArtinGalois.JG.ImpAt_ex := by
  unfold ArtinGalois.JG.ImpAt_ex ArtinGalois.JG.Jets
  intro U V A _ _ _ hJ π hπ
  letI : Algebra U.M.Y.𝕋 A := (π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))).toAlgebra
  haveI : IsArtinianRing A := by
    have := hJ.fin
    exact isArtinian_of_tower U.S.E inferInstance
  obtain ⟨ρY, hρ, -⟩ := U.hasRho.existsUnique
  let jκ : U.M.Y.O →+* IsLocalRing.ResidueField A :=
    ((IsLocalRing.residue A).comp (algebraMap U.S.E A)).comp
      (((IntermediateField.inclusion U.hcS).toRingHom.comp (oEp U.c)).comp U.M.eO.toRingHom)
  have hinj : Function.Injective jκ := by
    refine (RingHom.injective ((IsLocalRing.residue A).comp (algebraMap U.S.E A))).comp ?_
    intro a b h
    have h' : oEp U.c (U.M.eO a) = oEp U.c (U.M.eO b) := (IntermediateField.inclusion U.hcS).injective h
    exact U.M.eO.injective (Subtype.ext (congrArg (fun y : U.c.Ep => (y : DworkFamily.St.Ql U.B.p)) h'))
  have hc : (IsLocalRing.residue A).comp (algebraMap U.M.Y.𝕋 A) = jκ.comp U.M.Y.origin :=
    RingHom.ext fun t => jet_origin U V A π hπ t
  obtain ⟨r, hseed, hdet, -, hrep, -, -⟩ := U.hasRho.d ρY hρ A (IsLocalRing.ResidueField A) (IsLocalRing.residue A) jκ
    IsLocalRing.residue_surjective hinj hc
  refine ⟨readSeq r, ρY, hρ, r, hdet, hrep, ⟨_, inferInstance, IsLocalRing.residue A, jκ,
    IsLocalRing.residue_surjective, hinj, hc, hseed⟩, 1, fun s h => ?_⟩
  rw [readSeq_apply r s h]
  simp
