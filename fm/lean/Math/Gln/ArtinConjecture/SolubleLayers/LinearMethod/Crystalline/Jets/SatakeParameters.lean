import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.VertexCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Jet
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeBaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeVertices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.OneField
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Multivectors.Germ Polynomial
open Main.LayerFamilies (pl)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B) (M' : Model G' B)
  {A A' : Type} [CommRing A] [CommRing A'] {f : G.fam.TT →+* A}

theorem resDeg_eq (g : 𝔾 J.p) : Z.resDeg G.D.K.fixingSubgroup ((toAbsoluteGalois J.p g)⁻¹ • B.v₀) = (Multivectors.Par.unif (B.fld M.S.K g)).f := by
  rw [Multivectors.Par.place_eq]
  have ind := B.toZ.ind_inducedPlace (toAbsoluteGalois J.p g)
  obtain ⟨i, E⟩ := ClassFieldsTheory.LT.exists_emb (y := Z.PadicHeckeCharacter.pt G.D.K (B.toZ.inducedPlace (toAbsoluteGalois J.p g))) ind
  have q := Main.LayerFamilies.absNorm_place (k := G.D.K) (v := B.toZ.inducedPlace (toAbsoluteGalois J.p g))
  rw [B.toZ.char_inducedPlace] at q
  refine (Multivectors.Par.model_deg ⟨_, i, E, Subgroup.ext fun s => (LarsenPink.mem_localGaloisSubgroup_iff ind).trans ?_⟩ q).1
  rw [B.fixingSubgroup_fld]
  change _ ↔ B.dec g s ∈ M.S.K
  rw [M.fits.K, Fam.Hecke.toAbsoluteGalois_dec, ← B.toZ.loc_eq_res]; rfl

theorem toAbsoluteGalois_dec_mem (B : Base J.p) (s) : toAbsoluteGalois J.p (B.dec₀ s) ∈ B.v₀.D := by
  rw [← B.dec_one, Fam.Hecke.toAbsoluteGalois_dec, map_one, B.v₀_eq, congrFun (B.toZ.loc_eq_res 1) s]
  exact QPlace.mem_D.2 (QPlace.ext (((PadicHodge.trans J.p).range _ _ (B.toZ.ind_inducedPlace 1)).le ⟨s, rfl⟩))

theorem p_mem (k : DworkFamily.St.Fld) [NumberField k] (B : Base J.p) (g : GQ) : ↑J.p ∈ (pl k (g⁻¹ • B.v₀)).asIdeal := by
  rw [Main.LayerFamilies.natCast_mem_place_iff, Multivectors.Par.place_eq]; exact (R.Construct.isOver (B.toZ.char_inducedPlace g)).2

theorem germ_map (h : IsGerm G.fam f) (i : A →+* A') : IsGerm G.fam (i.comp f) :=
  ⟨fun w => (congrArg i (h.wt w)).trans i.map_one, fun a n => (h.unit a n).map i, fun a n => (h.nil a n).map i⟩

theorem hp_deg (a : Multiset ℂ) : (ArtinGalois.Fam.hp J a).coeff 0 = 1 ∧ (ArtinGalois.Fam.hp J a).natDegree ≤ a.card := by
  unfold ArtinGalois.Fam.hp
  induction a using Multiset.induction with
  | empty => simp
  | cons z a h =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    exact ⟨by rw [mul_coeff_zero, h.1]; simp, natDegree_mul_le_of_le h.2 (by compute_degree)⟩

variable (hF : Main.FamilyTheorems)
include hF

theorem OfGerm.isGerm [Algebra c.Ep A] [IsLocalRing A] [FiniteDimensional c.Ep A] {a : A →ₐ[c.Ep] c.Ep} (h : OfGerm a f) (hS : ArtinGalois.Fam.WeightRingProperties) : IsGerm G.fam f :=
  have k (t : G.fam.A) : (a (f (algebraMap _ _ t))).1 = G.fam.x0 t := (h.res _).trans (RingHom.congr_fun ((Main.CrystallineBoundaryPoints.atOrigin_iff_eq_origin hF hS G).2 rfl) t)
  ⟨h.wt, fun t n => (unit_iff a).2 fun z => n ((k t).symm.trans (congrArg Subtype.val z)), fun t z => nil_of a (Subtype.ext ((k t).trans z))⟩

end ArtinSoluble.L.Crys.CrystallineJets
