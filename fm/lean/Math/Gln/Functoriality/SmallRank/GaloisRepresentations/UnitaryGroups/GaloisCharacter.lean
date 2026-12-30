import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace UnitarySimilitudeShimura
theorem eGal : GaloisCharacterOfHeckeCharacter := by
  intro k _ ω hω ⟨m, hm, hmω⟩
  have : NeZero m := ⟨hm.ne'⟩
  have fin : ((ω.range : Set ℂˣ)).Finite := by
    rw [MonoidHom.coe_range]
    refine (Set.finite_range (fun z : rootsOfUnity m ℂ => (z : ℂˣ))).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨ω y, (mem_rootsOfUnity _ _).2 (hmω y)⟩, rfl⟩
  have fi : ω.ker.FiniteIndex := ⟨by
    rw [Subgroup.index_ker]; have : Finite ω.range := fin.to_subtype; exact (Nat.card_pos (α := ω.range)).ne'⟩
  obtain ⟨χ, N, hN, hN1, e⟩ := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).surj k ℂˣ ω hω.1 fi hω.2
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin hN hN1
  have loc : ∀ v P hP ho (w : WW k P) (g : Gal k), (g : G) = w →
      ω (atI v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) = χ g := fun v P hP ho w g eg => by
    rw [← e]; exact ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k ℂˣ χ hc).2.2.2 v P hP ho w g _ eg (isLocalIdeleAtFinitePlace_localIdele v _)
  have od_rec : ∀ v P hP ho (w : WW k P), od (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) = -deg k P w :=
    fun v P hP ho w => completion_ord_eq_iff.2 (by rw [neg_neg]; exact rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w)
  refine ⟨χ⁻¹, ⟨hω, fun v P hP ho hu φ hφ a => ?_⟩, AutomorphicRepresentationsGL.finOrd hN (fun g hg => by simp [hN1 g hg]),
    ⟨N, hN, fun g hg => by simp [hN1 g hg]⟩, fun v P hP ho hu g hg => ?_⟩
  · obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ a
    have hw : (w : G) ∈ WW k P := w.2
    have hg : (w : G) ∈ Gal k := (weilGroup_le_loc hw).2
    rw [loc v P hP ho w ⟨w, hg⟩ rfl, od_rec]
    have hd := frob_dec hφ hw
    set d := deg k P w
    have e1 : (⟨w, hg⟩ : Gal k) = φ ^ d * ⟨(φ ^ d : G)⁻¹ * w, hd.2⟩ := by
      ext; simp
    have e2 := hu ⟨_, hd.2⟩ hd.1
    simp only [MonoidHom.inv_apply, inv_eq_one] at e2
    rw [e1, map_mul, e2, mul_one, map_zpow, MonoidHom.inv_apply, inv_zpow', neg_neg]
  · have hII : (g : G) ∈ LocalInertiaGroup k P := ⟨hg, g.2⟩
    have hw : (g : G) ∈ WW k P := (weil.le ⟨k, inferInstance, v, P, hP, ho⟩).1 hII
    have := loc v P hP ho ⟨g, hw⟩ g rfl
    rw [hu _ (mem_completionUnits_iff_ord.2 (by rw [od_rec]; simp [deg_eq_zero_of_mem_localInertiaGroup hII]))] at this
    simp [← this]
end UnitarySimilitudeShimura
