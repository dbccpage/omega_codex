import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalars
import Gln.ArtinConjecture.GaloisFields.Families.GermData.Existence
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GermIntegrality
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.JG

def iO (U : At) : U.c.O →+* LocalLiftingRing.OE U.S.E where
  toFun o := ⟨o.1, U.hcS o.2.1, o.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def J0 (B ι : Type) [CommRing B] : Ideal (MvPowerSeries ι B) := (⊥ : Ideal B).comap (MvPowerSeries.constantCoeff (σ := ι))

theorem hausJ0 (B ι : Type) [CommRing B] [Finite ι] : IsHausdorff (J0 B ι) (MvPowerSeries ι B) := by
  unfold J0
  infer_instance

theorem mem_J0 {B ι : Type} [CommRing B] {f : MvPowerSeries ι B} : f ∈ J0 B ι ↔ MvPowerSeries.constantCoeff f = 0 := by
  simp [J0]

theorem key (U : At) (V : GermData U) :
    ∃ ρ : Iwasawa U.c.O (Dg U.Gr.D) →+* MvPowerSeries U.Δ.d11.gs (LocalLiftingRing.OE U.S.E),
      V.j.comp (ArtinGaloisProofs.F9_germ.iwasawaToGerm U.Gr.D U.c) = (MvPowerSeries.map (ArtinGalois.BImp.toE U.S.E)).comp ρ := by
  have : PComplete U.B.p U.c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete ArtinGalois.Fam.coefficientRingProperties_holds U.c
  have : IsFiniteZpModule U.B.p (WeightGroup U.Gr.D) := ArtinGaloisProofs.f6_64.WeightGroup_isFiniteZpModule U.Gr.D
  obtain ⟨x, hx, hgx⟩ := V.toGerm
  obtain ⟨idx, hbij, hidx⟩ := ArtinGaloisProofs.GermDataExistence.exists_idx U
  let e := Equiv.ofBijective idx hbij
  have : Finite U.Δ.d11.gs := Finite.of_equiv _ e.symm
  choose z hz hdia using fun q => ArtinGaloisProofs.GermDataExistence.exists_diamond_operator_eq U q (idx q) (hidx q)
  let u : Fin U.Gr.D.r → ℤ_[U.B.p]ˣ := fun i => (hz (e.symm i)).unit
  let a : Fin U.Gr.D.r → MvPowerSeries U.Δ.d11.gs (LocalLiftingRing.OE U.S.E) := fun i => MvPowerSeries.X (e.symm i)
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [a]
  let ρ : Iwasawa U.c.O (Dg U.Gr.D) →+* MvPowerSeries U.Δ.d11.gs (LocalLiftingRing.OE U.S.E) :=
    (MvPowerSeries.substAlgHom ha).toRingHom.comp
      ((MvPowerSeries.map (iO U)).comp (coords U.c.O (ArtinGaloisProofs.GermDataExistence.scale u)).toAlgHom.toRingHom)
  have hX : ∀ i, ρ (of U.c.O ((ArtinGaloisProofs.GermDataExistence.scale u).symm (.ofAdd (Pi.single i 1)))) = 1 + MvPowerSeries.X (e.symm i) := by
    intro i
    show MvPowerSeries.substAlgHom ha (MvPowerSeries.map (iO U)
      (coords U.c.O (ArtinGaloisProofs.GermDataExistence.scale u) (of U.c.O ((ArtinGaloisProofs.GermDataExistence.scale u).symm (.ofAdd (Pi.single i 1)))))) = _
    rw [coords_of_basis, map_add, map_one, MvPowerSeries.map_X, map_add, map_one, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X ha]
  have hF : ∀ i, V.j (ArtinGaloisProofs.F9_germ.iwasawaToGerm U.Gr.D U.c (of U.c.O ((ArtinGaloisProofs.GermDataExistence.scale u).symm (.ofAdd (Pi.single i 1))))) =
      1 + MvPowerSeries.X (e.symm i) := by
    intro i
    rw [ArtinGaloisProofs.GermDataExistence.scale_symm_single]
    have h1 := V.diamondCondition (e.symm i) (ArtinGaloisProofs.GermDataExistence.indexedPlaceOver U (e.symm i)) fun n => rfl
    have he : idx (e.symm i) = i := e.apply_symm_apply i
    rw [hdia, ← RingHom.comp_apply V.g, ArtinGaloisProofs.F9_germ.toGerm_sig hgx] at h1
    simp only [ArtinGaloisProofs.F9_germ.sig, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of] at h1
    rw [← h1, he]
    rfl
  have := hausJ0 U.S.E U.Δ.d11.gs
  refine ⟨ρ, ringHom_ext_basis (ArtinGaloisProofs.GermDataExistence.scale u) (J0 U.S.E U.Δ.d11.gs)
    (fun i => ?_) (fun o => ?_) (fun i => ?_)⟩
  · rw [RingHom.comp_apply, hF, mem_J0]
    simp
  · have h1 : ArtinGaloisProofs.F9_germ.iwasawaToGerm U.Gr.D U.c (algebraMap U.c.O _ o) = MvPowerSeries.C (ArtinGaloisProofs.F9_germ.oEp U.c o) := by
      simp [ArtinGaloisProofs.F9_germ.iwasawaToGerm, MvPowerSeries.algebraMap_apply]
    have h2 : ρ (algebraMap U.c.O _ o) = MvPowerSeries.C (iO U o) := by
      show MvPowerSeries.substAlgHom ha (MvPowerSeries.map (iO U) (coords U.c.O (ArtinGaloisProofs.GermDataExistence.scale u) (algebraMap U.c.O _ o))) = _
      rw [AlgEquiv.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      have h3 := (MvPowerSeries.substAlgHom ha).commutes (iO U o)
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h3
      simpa using h3
    rw [RingHom.comp_apply, h1, V.scal, RingHom.comp_apply, h2, MvPowerSeries.map_C]
    rfl
  · rw [RingHom.comp_apply, hF, RingHom.comp_apply, hX]
    simp

end ArtinGaloisProofs.GermIntegrality
