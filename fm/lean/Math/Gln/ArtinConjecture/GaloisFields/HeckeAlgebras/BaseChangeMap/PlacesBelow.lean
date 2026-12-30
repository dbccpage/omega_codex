import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨e, he⟩ := h
    exact ih.trans he.1

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem placeBelow_eq (h : k ≤ k') {w : RamanujanSelberg.Pl k'} {v : RamanujanSelberg.Pl k} {P : Ideal Zb} (hw : Lies P w) (hv : Lies P v) :
    AutomorphicTensorProduct.und h w = v :=
  HeightOneSpectrum.ext ((ArtinGaloisProofs.F8E_pol.lies_place_below h hw).2.symm.trans hv.2)

theorem placeBelow_eq_of_liesOver (h : k ≤ k') {w : RamanujanSelberg.Pl k'} {v : RamanujanSelberg.Pl k} (hov : PlaceLiesAbove w v) : AutomorphicTensorProduct.und h w = v := by
  obtain ⟨P, hP, hw, hv⟩ := hov
  exact placeBelow_eq h ⟨hP, hw⟩ ⟨hP, hv⟩

theorem liesOver_placeBelow₃ (h : k ≤ k') (w : RamanujanSelberg.Pl k') : PlaceLiesAbove w (AutomorphicTensorProduct.und h w) := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  exact ⟨P, hP.1, hP.2, (ArtinGaloisProofs.F8E_pol.lies_place_below h hP).2⟩

theorem exp_unique {w' : RamanujanSelberg.Pl k'} {w : RamanujanSelberg.Pl k} {e e' : ℕ} (h : LiesOverWithResidueDegree w' w e) (h' : LiesOverWithResidueDegree w' w e') : e = e' :=
  Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm w) (h.2.symm.trans h'.2)

theorem exists_residueDegree_place_below (h : k ≤ k') (w : RamanujanSelberg.Pl k') : ∃ e, LiesOverWithResidueDegree w (AutomorphicTensorProduct.und h w) e := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w.asIdeal.LiesOver (AutomorphicTensorProduct.und h w).asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm⟩
  exact ⟨_, liesOver_placeBelow₃ h w, (Ideal.absNorm_pow_inertiaDeg (AutomorphicTensorProduct.und h w).asIdeal w.asIdeal).symm⟩

variable {B : Base} {D D' : Datum B}

theorem hK (L : DatumLiesOver D D') : D.K ≤ D'.K := reach_le L.reach

theorem eventually_place_below_notMem [CanP] (L : DatumLiesOver D D') (hS : ContainsBadPlacesAbove D D') :
    ∀ᶠ n in NatHyperfilter₂, ∀ w' : PlaceOutsideLevel D' n, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (AutomorphicTensorProduct.und (hK L) w'.1) := by
  have hn : ∀ᶠ n in NatHyperfilter₂, n ≠ 0 := Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite_ne 0)
  filter_upwards [L.hR, hn] with n hR h0 w' hin
  obtain ⟨v, hv, hwv⟩ := hin
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w'.1
  have hPK := ArtinGaloisProofs.F8E_pol.lies_place_below (hK L) hP
  have hPv : Lies P v := by
    have h1 := ArtinGaloisProofs.F8E_pol.lies_place_below D.hFK hPK
    rwa [placeBelow_eq_of_liesOver D.hFK hwv] at h1
  have hP' := ArtinGaloisProofs.F8E_pol.lies_place_below D'.hFK hP
  have hov : PlaceLiesAbove (AutomorphicTensorProduct.und D'.hFK w'.1) v := ⟨P, hP.1, hP'.2, hPv.2⟩
  apply w'.2
  refine ⟨AutomorphicTensorProduct.und D'.hFK w'.1, ?_, liesOver_placeBelow₃ D'.hFK w'.1⟩
  rcases hv with hv | hv
  · exact Or.inl (hS _ _ hov hv)
  · simp only [Datum.AuxiliaryPlaceSet₂, if_neg h0] at hv
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨i', -, e⟩ := hR.2.1 i _ hov
    refine Or.inr ?_
    simp only [Datum.AuxiliaryPlaceSet₂, if_neg h0]
    exact ⟨i', e.symm⟩

theorem local_data_consistent : LocalCorrespondence.LocalDataNonempty := LocalCorrespondence.Fin1.san LocalCorrespondence.dic

theorem ext_exists {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F) (v' : RamanujanSelberg.Pl F') (ho : PlaceLiesAbove v' v) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf v'), EOv h e := by
  letI : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨P, hP, e1, e2⟩ := ho
  obtain ⟨e, he⟩ := local_data_consistent.2.2 F F' v'
  have hu : v'.under (𝓞 F) = v := by
    apply HeightOneSpectrum.ext
    show v'.asIdeal.under (𝓞 F) = v.asIdeal
    haveI : IsScalarTower F F' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower (𝓞 F) (𝓞 F') Zb := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
    rw [← e1, ← e2, Ideal.under_under]
  subst hu
  exact ⟨e, he⟩

theorem norm_iff {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (a : v.adicCompletion F) :
    ‖a‖ = 1 ↔ Valued.v a = 1 := by
  have h1 := Valued.toNormedField.norm_le_one_iff (x := a)
  have h2 := Valued.toNormedField.norm_lt_one_iff (x := a)
  constructor
  · intro h
    refine le_antisymm (h1.1 h.le) (not_lt.1 fun hh => ?_)
    have := h2.2 hh
    linarith
  · intro h
    refine le_antisymm (h1.2 h.le) (not_lt.1 fun hh => ?_)
    exact (h2.1 hh).ne h

theorem nu_snd [CanP] (L : DatumLiesOver D D') (g : WeightGroup D') : (L.ν (g, 1)).2 = 1 := by
  haveI : Fintype D'.P := (D'.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub).fintype
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  let Φ : (∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) →* Dg D :=
    (MonoidHom.snd _ _).comp (L.ν.comp ((MonoidHom.inl _ _).comp (QuotientGroup.mk' _)))
  show Φ f = 1
  rw [← Finset.univ_prod_mulSingle f, map_prod]
  refine Finset.prod_eq_one fun v' _ => ?_
  obtain ⟨v, hv, hov⟩ := (L.hP v'.1).1 v'.2
  obtain ⟨e, he⟩ := ext_exists L.hF v v'.1 hov
  let u := f v'
  have hu : Valued.v ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = 1 := by
    refine le_antisymm u.val.2 ?_
    have h3 : Valued.v ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) *
        Valued.v (((u⁻¹ : (v'.1.adicCompletionIntegers D'.F)ˣ) : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = 1 := by
      rw [← map_mul, ← Submonoid.coe_mul, Units.mul_inv, Submonoid.coe_one, map_one]
    calc 1 = _ := h3.symm
      _ ≤ _ * 1 := mul_le_mul' le_rfl (u⁻¹).val.2
      _ = _ := mul_one _
  have hn : Valued.v (e.nm ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F)) = 1 :=
    (norm_iff v _).1 (ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one e ((norm_iff v'.1 _).2 hu))
  have hne : e.nm ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) ≠ 0 := fun h => by
    rw [h, map_zero] at hn; exact zero_ne_one hn
  let x : (v.adicCompletionIntegers D.F)ˣ :=
    ⟨⟨_, hn.le⟩, ⟨(e.nm ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F))⁻¹,
      show Valued.v ((e.nm ((u : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F))⁻¹ : v.adicCompletion D.F) ≤ 1 by
        rw [map_inv₀, hn, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩
  have h := L.νW v' ⟨v, hv⟩ e he u x rfl
  have ha : (Pi.mulSingle v' u : ∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) = atv v' u := rfl
  show Φ (Pi.mulSingle v' u) = 1
  rw [ha]
  exact congrArg Prod.snd h

end ArtinGaloisProofs.F8R_T
