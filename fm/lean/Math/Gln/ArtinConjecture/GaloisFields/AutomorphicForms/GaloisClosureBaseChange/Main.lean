import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e52
open DworkFamily.St (Fld AbsGaloisRat Qb)
open ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem exists_galois (E : Fld) [NumberField E] :
    ∃ (L : Fld) (_ : NumberField L), E ≤ L ∧ ArtinGalois.Top.GalQ L := by
  haveI hn : Normal ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.normal ℚ E Qb
  refine ⟨IntermediateField.normalClosure ℚ E Qb,
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance },
    IntermediateField.le_normalClosure E, bot_le, fun g _ h hh => ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hmem : g⁻¹ x ∈ IntermediateField.normalClosure ℚ E Qb :=
    IntermediateField.normal_iff_forall_map_le.1 hn (g⁻¹ : AbsGaloisRat).toAlgHom ⟨x, hx, rfl⟩
  have hfix : h (g⁻¹ x) = g⁻¹ x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ hmem
  show g (h (g⁻¹ x)) = x
  rw [hfix]
  exact g.apply_symm_apply x

theorem layer_of_galois_over_rat (M : Fld) [NumberField M] (hG : ArtinGalois.Top.GalQ M) : ArtinGalois.Aut.Layer M := by
  haveI hb : NumberField (⊥ : Fld) :=
    { to_charZero := inferInstance
      to_finiteDimensional := (IntermediateField.botEquiv ℚ Qb).symm.toLinearEquiv.finiteDimensional }
  refine ⟨⊥, M, hb, IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv, bot_le, ?_, hG⟩
  haveI hN : ((CharactersWithLocalConditions.Gal M).subgroupOf (CharactersWithLocalConditions.Gal M)).Normal := ⟨fun a _ g => by
    simp⟩
  haveI : Subsingleton (CharactersWithLocalConditions.Gal M ⧸ (CharactersWithLocalConditions.Gal M).subgroupOf (CharactersWithLocalConditions.Gal M)) :=
    QuotientGroup.subsingleton_iff.2 (Subgroup.subgroupOf_self _)
  exact ⟨le_rfl, inferInstance, hN, inferInstance⟩

theorem weakBaseChangeFromRat_of_inducible (h31 : WeakInductionBaseChangeOfTwists (fun n => n - 1)) (K : Fld) [NumberField K] (hK : Inducible K) : HasWeakBaseChangeFromRat K :=
  fun π hπ => h31 ℚ K π hπ fun σ hσ _ => hK σ hσ

theorem good_of_inducible_of_spherical (hT : TowAll) (K : Fld) [NumberField K] (hK : Inducible K) (σ : RamanujanSelberg.Form K) (hσ : Sph σ.φ) : Gd σ :=
  ⟨hT K σ hσ, fun g hg => hK g hg.1⟩

theorem e52_of (hW : ArtinGalois.Top.W) (hT : TowAll) (h31 : WeakInductionBaseChangeOfTwists (fun n => n - 1)) (h52 : WeakInductionExists) : InducibleRelativeStep := by
  intro K K' _ _ h hK hK' σ hσ
  obtain ⟨M, hMn, hKM, hMG⟩ := exists_galois K
  have hM : Inducible M := hW M (layer_of_galois_over_rat M hMG)
  exact h52 K K' M h hKM hK hMG hM (weakBaseChangeFromRat_of_inducible h31 K hK) (weakBaseChangeFromRat_of_inducible h31 M hM) (good_of_inducible_of_spherical hT K hK) σ hσ
    (good_of_inducible_of_spherical hT K' hK' σ hσ)

end ArtinGaloisProofs.e_e52

namespace ArtinGalois.EN

theorem weakInductionTowerReduction_holds : ArtinGalois.EN.WeakInductionTowerReduction := by
  unfold ArtinGalois.EN.WeakInductionTowerReduction
  exact fun _ _ hW hT h31 h52 => ArtinGaloisProofs.e_e52.e52_of hW hT h31 h52

end ArtinGalois.EN
