import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Steps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GroundFieldData
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.LyingOver
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Main LayerFamilies Polynomial
open ArtinGalois.Fam (DatumLiesOver IsFamilyBaseChangeMap)
open FrobeniusInertiaGalois₂ (Gal Gal_anti)
open Lines (inK inK_of_mem)
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G G' : Ground Δ c} {Bl : Base B.p} (M : Model G Bl) (M' : Model G' Bl)

variable (G G') in
structure Down where
  l : DatumLiesOver G.D G'.D
  f : G'.fam.TT →+* G.fam.TT
  bc : IsFamilyBaseChangeMap G'.fam G.fam l f
  j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension
  overW : IsLinearExtensionOverW G G' f j
  map_familySection : ∀ s, j (G'.fam.sW s) = G.fam.sW (ArtinGalois.Fam.iwasawaAlgebraMap (.id _) l.ν l.cont s)

theorem nonempty_down (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) (l : DatumLiesOver G.D G'.D) : Nonempty (Down G G') :=
  (exists_baseChangeMap hF hM l).elim fun f bc => (exists_isLinearExtensionOverW bc).elim fun j h => ⟨l, f, bc, j, h.1, h.2⟩

namespace Down
variable (d : Down G G')
include d

theorem K_eq : M'.S.K = M.S.K ⊓ M'.S.F := SetLike.ext fun g => by
  have : G'.D.K = G.D.K ⊔ G'.D.F := by
    rw [G.datumOf.2.1, G'.datumOf.2.1, ArtinGalois.Data.Kf, ArtinGalois.Data.Kf, sup_right_comm _ (DworkFamily.St.cyc _), sup_assoc _ G.D.F, sup_of_le_right d.l.hF]
  rw [OpenSubgroup.mem_inf, M.fits.K, M'.fits.K, M'.fits.F, this]; exact mem_sup

theorem le : M'.S.K ≤ M.S.K := (d.K_eq M M').trans_le inf_le_left

theorem fixedPlaces_eq : M'.S.pR = M.S.pR := by rw [← M.level, ← M'.level, level_eq d.l (d.le M M') M.fake M'.fake]

theorem R_eq : M'.S.R = M.S.R := Set.ext fun w =>
  ⟨fun h => ((d.fixedPlaces_eq M M').le (.inr h)).resolve_left (M'.S.R_deep w h).1.not_mem_pPlaces,
    fun h => ((d.fixedPlaces_eq M M').ge (.inr h)).resolve_left (M.S.R_deep w h).1.not_mem_pPlaces⟩

def hom : M'.Y.𝕋 →+* M.Y.𝕋 := M.e.symm.toRingHom.comp (d.f.comp M'.e.toRingHom)

theorem isBaseChange (h2 : PartB2 Δ) : M.Y.IsBaseChange M'.Y (d.hom M M') := by
  have le := d.le M M'
  refine ⟨le, c_eq h2 M.fits M'.fits d.l, fun g _ => Units.ext (by rw [M.fits.ω, M'.fits.ω, G.initialFamilyOf.2.1, G'.initialFamilyOf.2.1]), fun g hg => ?_,
    isLocalHom_of_finite _, fun w hw sp => ?_⟩
  · rw [M.fits.rot g (M.S.K_le_F (le hg)), M'.fits.rot g (M'.S.K_le_F hg), G.initialFamilyOf.2.2.1, G'.initialFamilyOf.2.2.1]
  obtain ⟨v, g, hg, rfl⟩ := LayerFamilies.exists_rep M'.S.K w
  rw [d.fixedPlaces_eq M M', Set.union_self, M.S.isGoodModulus_basePlaces.stable.smul_mem_iff (le hg)] at hw
  have sp : (Place.ofSeq B.p v).D ⊓ M'.S.K.toSubgroup = (Place.ofSeq B.p v).D ⊓ M.S.K.toSubgroup :=
    le_antisymm (fun _ h => ⟨h.1, le h.2⟩) fun x h => ⟨h.1, (mul_mem_cancel_left hg).1 ((mul_mem_cancel_right (inv_mem hg)).1
      (sp ⟨Place.conj_mem_D_smul.2 h.1, M.S.conj_mem_K (M.S.K_le_F (le hg)) h.2⟩))⟩
  obtain ⟨k, _, _, i, inj⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (i : M.Y.𝕋 →+* k), Function.Injective i :=
    ⟨AlgebraicClosure (FractionRing M.Y.𝕋), _, inferInstance, (algebraMap (FractionRing M.Y.𝕋) _).comp (algebraMap _ _),
      (algebraMap (FractionRing M.Y.𝕋) _).injective.comp (IsFractionRing.injective M.Y.𝕋 _)⟩
  obtain ⟨e, r, e0, he, -, r1, r2⟩ := powRoots d.bc M.fits.K M'.fits.K ((M.fake.level v (fun n => pl _ (v n)) fun _ => rfl).1.1 (M.level ▸ hw))
    (i.comp M.e.symm.toRingHom)
  obtain rfl : e = 1 := by
    rw [Place.resDeg, Place.resDeg, sp] at he
    have := he.trans_le (Nat.div_le_of_le_mul (mul_one _).ge); omega
  simp only [pow_one, Multiset.map_id'] at r2
  rw [← r1, ← Polynomial.map_map] at r2
  rw [M'.H_smul _ g hg, M.H_smul _ g (le hg), hom, ← Polynomial.map_map, ← Polynomial.map_map,
    M'.H v (fun n => pl _ (v n)) (d.fixedPlaces_eq M M' ▸ hw) fun _ => ⟨inferInstance, rfl⟩, Polynomial.map_injective _ (by exact inj.comp M.e.symm.injective) r2,
    ← M.H v (fun n => pl _ (v n)) hw fun _ => ⟨inferInstance, rfl⟩, Polynomial.map_map, M.e.symm_toRingHom_comp_toRingHom, Polynomial.map_id]

end Down

variable (cl : CrystallineBoundaryPoints.Claims Δ) (low : G.D.F = Δ.d9.F)
include cl low

theorem exists_hyp : ∃ τ, BoundaryDataConstruction.Hyp Δ.d10 M.S Bl.toZ τ :=
  (CrystallineBoundaryPoints.exists_ind Bl.toZ Δ.d3.hP).imp fun _ h => CrystallineBoundaryPoints.hyp M.toMain low cl (by rw [h.2]; rfl)

theorem exists_refl {ρ} (hA : R.FamilyAxisAndDeterminant M.Y ρ) : ∃ g ∉ M.S.E.E, toAbsoluteGalois B.p g ∈ Gal Δ.d10.Ω ∧ eps B.p g = -1 ∧
    ∃ h : M.S.IsNontrivialInGamma (g * g), D.FamilyExistence₇.RegAt ρ (CrystallineBoundaryPoints.om M.toMain) ⟨_, h.1⟩ (RingHom.ker M.Y.origin) := by
  have H := cl.inOmega
  obtain ⟨r, -, hr, -, i0, -, s0, -⟩ := BoundaryDataConstruction.exists_reg H cl.cExists cl.axis cl.b2_4 (H.ground.mem_FM_of_isComplexConjugation G.A.hc0) (H.ground.cx _ G.A.hc0).2.2.1 (a := G.A.a) (by
    obtain ⟨-, -, -, c4, -, c6, c7⟩ := G.initialFamilyOf
    have e : Gal (Δ.d2.k ⊔ Δ.d9.F ⊔ Δ.d6.M) = Gal (G.D.kF ⊔ G.A.M) := Subgroup.ext fun g => by
      have : g ∈ Gal Δ.d9.F → (g ∈ Gal Δ.d2.k ↔ g ∈ Gal Δ.d2.E) := fun k => (R.Construct.mem_k (H.gal_le_gal_subfield k)).trans R.Construct.quadChar_eq_one
      simp only [ArtinGalois.Fam.Datum.kF, c4, low, Δ.base.2.2.2.2, R.Construct.mem_sup]; clear * - this; tauto
    rw [le_antisymm (BoundaryDataConstruction.le_of_gal e.ge) (BoundaryDataConstruction.le_of_gal e.le), ← c6, ← c7]; exact G.A.isW)
  obtain ⟨τ, H⟩ := exists_hyp M cl low
  refine ⟨ofAbsGaloisRat _ r, (H.fields hr).g₀_notMem, (H.fields hr).g₀_mem, (H.fields hr).eps_g₀, (H.fields hr).g₀_good, ?_⟩
  have o : ρ.map M.Y.origin = .of (M.Y.seed.res (L := M.S.K.toSubgroup) M.S.K_le_kF) := by
    rw [R.Family.origin, ← Det.map_map, hA.axis, Det.map_of]
    congr 1
    ext g i j
    change Iwasawa.aug M.Y.O _ (if i = M.S.act g j then algebraMap _ _ (M.Y.ψ j g).val * Iwasawa.of M.Y.O (M.S.ξ j g) else 0) = if i = M.S.act g j then (M.Y.ψ j g).1 else 0
    split_ifs <;> simp
  obtain ⟨P, Q, pq, -, k⟩ := CrystallineBoundaryPoints.seed_conj M.toMain low
  rw [← RingHom.ker_comp_of_injective _ (CrystallineBoundaryPoints.toQ_injective M.toMain)]
  exact CrystallineBoundaryPoints.regAt' M.toMain low (by rw [← Det.map_map, o, Det.map_of]; rfl) (j := .id _) Function.injective_id i0 pq k (by simpa [pow_two] using s0)

end ArtinSoluble.L.Crys.CrystallineJets
