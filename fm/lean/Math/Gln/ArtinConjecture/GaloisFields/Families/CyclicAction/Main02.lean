import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.WeightGroupAutomorphism
import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.CyclicFromCharacter
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Fam ArtinSoluble ArtinSoluble.R
open scoped Pointwise Classical
noncomputable section
namespace ArtinGaloisProofs.rk_cyc
variable {B : Base} [CanP] {D : Datum B} {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {A : F0 D} {S : Setting B.p}

omit [CanP] in
theorem ofAbsGaloisRat_mem (hF : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S) (g : Gal D.F) : ofAbsGaloisRat B.p (g : AbsGaloisRat) ∈ S.F :=
  (hF.F _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact g.2)

def toLimitFieldGroup (hF : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S) : ↥(Gal D.F) →* ↥S.F.toSubgroup :=
  ((ofAbsGaloisRat B.p).comp (Gal D.F).subtype).codRestrict S.F.toSubgroup (fun g => ofAbsGaloisRat_mem hF g)

omit [CanP] in
theorem pi_eq {f : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc S.F f) (g : S.F.toSubgroup) (h : ofAbsGaloisRat B.p (toAbsoluteGalois B.p g) ∈ S.F) :
    C.π g = C.π ⟨ofAbsGaloisRat B.p (toAbsoluteGalois B.p g), h⟩ := by
  have h1 : C.π (⟨ofAbsGaloisRat B.p (toAbsoluteGalois B.p g), h⟩⁻¹ * g) = 1 :=
    C.fixed _ (by simp)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

end ArtinGaloisProofs.rk_cyc

open ArtinGaloisProofs.rk_cyc in
theorem ArtinGalois.ReciprocityTheoremAssembly.n_CycJoin_holds : ArtinGalois.ReciprocityTheoremAssembly.N_CycJoin := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_CycJoin ArtinGalois.ReciprocityTheoremAssembly.CycJoin
  intro _ _ B Δ D D' A A' L S S' n C τ hGA hGA' hFA hFA' _ hlev hcuts hspl hτ
  let ψF : ↥(Gal D.F) →* Multiplicative (ZMod (B.p ^ n)) := C.π.comp (toLimitFieldGroup hFA)
  have hkerF : ∀ g : Gal D.F, ψF g = 1 ↔ (g : AbsGaloisRat) ∈ Gal D'.F := by
    intro g
    show C.π (toLimitFieldGroup hFA g) = 1 ↔ _
    rw [← (hcuts.2 _)]
    show ofAbsGaloisRat B.p (g : AbsGaloisRat) ∈ S'.F ↔ _
    rw [hFA'.F, toAbsGaloisRat_ofAbsGaloisRat]
  have hτF : toAbsoluteGalois B.p τ ∈ Gal D.F := (hFA.F _).1 (S.K_le_F τ.2)
  have hψτ : ψF ⟨toAbsoluteGalois B.p τ, hτF⟩ = Multiplicative.ofAdd 1 := by
    rw [← hτ]
    exact (pi_eq C ⟨τ, S.K_le_F τ.2⟩ _).symm
  obtain ⟨cF, -⟩ := cyc_of D.F D'.F L.hF (B.p ^ n) ψF hkerF ⟨_, hτF⟩ hψτ
  have hK' : D'.K = D.K ⊔ D'.F := by
    rw [hGA'.1.2.1, hGA.1.2.1]
    unfold ArtinGalois.Data.Kf
    rw [sup_right_comm _ (cyc B.p) D'.F, sup_assoc _ D.F D'.F, sup_eq_right.2 L.hF]
  have hKF : Gal D.K ≤ Gal D.F := gal_le D.hFK
  let ψK : ↥(Gal D.K) →* Multiplicative (ZMod (B.p ^ n)) := ψF.comp (Subgroup.inclusion hKF)
  have hkerK : ∀ g : Gal D.K, ψK g = 1 ↔ (g : AbsGaloisRat) ∈ Gal D'.K := by
    intro g
    show ψF (Subgroup.inclusion hKF g) = 1 ↔ (g : AbsGaloisRat) ∈ (D'.K).fixingSubgroup
    rw [hK', IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf, hkerF]
    exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩
  have hτK : toAbsoluteGalois B.p τ ∈ Gal D.K := (hFA.K _).1 τ.2
  have hKK : D.K ≤ D'.K := hK' ▸ le_sup_left
  obtain ⟨cK, hgen⟩ := cyc_of D.K D'.K hKK (B.p ^ n) ψK hkerK ⟨_, hτK⟩ hψτ
  have hs := hGA.2.1
  have hs' := hGA'.2.1
  refine ⟨⟨L, cF, hK', cK, toAbsoluteGalois B.p τ, ⟨hτK, fun g hg => hgen ⟨g, hg⟩⟩,
    ⟨hs'.1.trans hs.1.symm, hs'.2.1.trans hs.2.1.symm, hs'.2.2.1.trans hs.2.2.1.symm,
      hs'.2.2.2.2.2.1.trans hs.2.2.2.2.2.1.symm, hs'.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.symm⟩,
    hlev, sig L (toAbsoluteGalois B.p τ) hτF cF.2.2.2.1, sig_cont L _ hτF cF.2.2.2.1,
    sig_W L _ hτF cF.2.2.2.1, sig_D L _ hτF cF.2.2.2.1⟩, rfl, rfl, ?_⟩
  intro P hP h hh
  rw [Subgroup.mem_inf] at hh
  refine (hkerF ⟨h, hh.2⟩).1 ?_
  show C.π (toLimitFieldGroup hFA ⟨h, hh.2⟩) = 1
  have hw : Place.ofQ B.p ⟨P, hP.1⟩ ∈ pPlaces B.p := by
    show (Place.ofSeq B.p fun _ => (⟨P, hP.1⟩ : QPlace)).char = _
    rw [Place.char_ofSeq, QPlace.char_eq_of_mem B.fp.out hP.2]
    rfl
  refine hspl _ hw _ ?_
  show ofAbsGaloisRat B.p h • Place.ofQ B.p ⟨P, hP.1⟩ = Place.ofQ B.p ⟨P, hP.1⟩
  show ArtinSoluble.ofSeq B.p (fun _ => h) • Place.ofSeq B.p (fun _ => (⟨P, hP.1⟩ : QPlace)) = _
  rw [Place.ofSeq_smul]
  congr 1
  funext _
  exact QPlace.ext hh.1
