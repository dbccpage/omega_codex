import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Krasner
import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.CMCompositum
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St

theorem fd_le {E E' : Fld} (h : E ≤ E') [FiniteDimensional ℚ E'] : FiniteDimensional ℚ E :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (RingHom.injective _)

theorem gal_le {E E' : Fld} (h : E ≤ E') : Gal E' ≤ Gal E := IntermediateField.fixingSubgroup_le h

theorem gal_sup_eq (E E' : Fld) : Gal (E ⊔ E') = Gal E ⊓ Gal E' := IntermediateField.fixingSubgroup_sup

theorem under_trans {A A' : Fld} (h : A ≤ A') (Q : Ideal Zb) :
    letI := ArtinGalois.alg h; (Q.under (𝓞 A')).under (𝓞 A) = Q.under (𝓞 A) := by
  letI := ArtinGalois.alg h
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Ideal.under_under (B := 𝓞 A') Q

end ArtinGaloisProofs.fields

open ArtinGaloisProofs.fields in
theorem ArtinGalois.GaloisTowerLayers.fieldsC2_holds : ArtinGalois.GaloisTowerLayers.FieldsC2 := by
  unfold ArtinGalois.GaloisTowerLayers.FieldsC2
  intro hGlob hTow hPeriodBoundChainProperty hLay
  unfold ArtinGalois.KrasnerFieldConstruction.FieldsC
  intro hLLC _ hFS
  unfold ArtinGalois.TopFieldSteps.Fields
  intro k k' L K _ _ _ _ hS hB Z y jw _
  obtain ⟨N, hNf, hLN, hNn, hloc⟩ := hGlob hLLC hFS k L (hS.le1.trans (hS.le2.trans hS.le3)) hS.fin Z y jw
  obtain ⟨F, hFf, hFT, hFc, hFD⟩ := hTow k Z N hNf hNn
  haveI : FiniteDimensional ℚ L := hS.fin
  haveI : FiniteDimensional ℚ F := hFf
  haveI : FiniteDimensional ℚ k' := fd_le (hS.le2.trans hS.le3)
  haveI nk1 : NumberField ↥(k ⊔ F) := ⟨⟩
  haveI nk1' : NumberField ↥(k' ⊔ F) := ⟨⟩
  haveI nK : NumberField ↥(K ⊔ F) := ⟨⟩
  haveI nL : NumberField ↥(L ⊔ F) := ⟨⟩
  haveI ck1 : IsCMField ↥(k ⊔ F) := cm_sup' k F hFf hFT
  have hup : ∀ E : DworkFamily.St.Fld, FiniteDimensional ℚ E → Relation.ReflTransGen IsPrimeDegreeGaloisStep E (E ⊔ F) := fun E hE => by
    have := lift_chain' hFc E hE
    rwa [bot_sup_eq, sup_comm] at this
  refine ⟨k ⊔ F, k' ⊔ F, K ⊔ F, L ⊔ F, le_sup_left, sup_le_sup_right hS.le1 F, sup_le_sup_right hS.le2 F,
    sup_le_sup_right hS.le3 F, le_sup_left, le_sup_left, le_sup_left, nk1, ck1, nk1', nK, nL,
    base_sup' k F hB, steps_of_chain' (hup k inferInstance), ?_, tower_of_chain' (hup K inferInstance) le_sup_left, inferInstance,
    gal_sup' hS F _, fun M'' _ h hl => hLay hS F hFf hFc M'' h hl, ?_, ?_⟩
  · haveI : IsTotallyComplex ↥(k ⊔ F) := inferInstance
    exact steps_of_chain' (lift_chain' (hPeriodBoundChainProperty hS) F hFf)
  · intro P hP
    letI := ArtinGalois.alg ((sup_le_sup_right hS.le2 F).trans (sup_le_sup_right hS.le3 F))
    refine unram _ (P.under (𝓞 ↥(k' ⊔ F))) ?_ P rfl
    intro Q hQ g hg
    have hk : k ≤ k' ⊔ F := hS.le1.trans le_sup_left
    have hkL : k' ⊔ F ≤ L ⊔ F := (sup_le_sup_right hS.le2 F).trans (sup_le_sup_right hS.le3 F)
    letI := ArtinGalois.alg (hk.trans hkL)
    have hQk : Q.under (𝓞 k) = (P.under (𝓞 k)).asIdeal := by
      rw [← under_trans hk Q, hQ.2]
      letI := ArtinGalois.alg hk
      haveI : IsScalarTower k ↥(k' ⊔ F) ↥(L ⊔ F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Ideal.under_under (B := 𝓞 ↥(k' ⊔ F)) P.asIdeal
    have hgF : g ∈ DworkFamily.St.Gal F := gal_le le_sup_right hg.2
    rw [gal_sup_eq]
    exact ⟨gal_le hLN (hFD Q hQ.1 ⟨_, hP, hQk⟩ ⟨hg.1, hgF⟩), hgF⟩
  · intro w v1 hv1
    refine hloc (k ⊔ F) le_sup_left w v1 hv1 ?_
    intro Q hQ hQv g hg
    have hQk : Q.under (𝓞 k) = w.1.asIdeal := by
      rw [← under_trans (le_sup_left : k ≤ k ⊔ F) Q, hQv]
      exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv1
    exact hFD Q hQ ⟨w.1, w.2, hQk⟩ ⟨hg.1, gal_le le_sup_right hg.2⟩
