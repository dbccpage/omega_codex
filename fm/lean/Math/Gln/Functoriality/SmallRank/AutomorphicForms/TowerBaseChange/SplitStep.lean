import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.OneStepRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitPlaceIsometry
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (ind_cl class_eq_of_iso)
open AutomorphicRepresentationsGL.ZelevinskyClassification (iso_of)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm gm_det)
section
variable {x y : Pt}
theorem pull_twist_char {c : y.K ≃+* x.K} (χ : Chr x) (a : Cl x) :
    pull c.toRingHom (tw χ a) = tw (χ.comp (Units.map c.toRingHom.toMonoidHom)) (pull c.toRingHom a) := by
  induction a using ind_cl with | h n ρ =>
  rw [tw_cl, pull_cl, pull_cl, tw_cl]
  refine class_eq_of_iso (iso_of fun g => ?_)
  show ((χ (GeneralLinearGroup.det (gm c g)) : ℂˣ) : ℂ) • ρ.π (gm c g) =
    (((χ.comp (Units.map c.toRingHom.toMonoidHom)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • ρ.π (gm c g)
  rw [show GeneralLinearGroup.det (gm c g) = Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g) from
    Units.ext (gm_det g)]
  rfl
theorem units_map_cont {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) : Continuous (Units.map c.toRingHom.toMonoidHom) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact h.cont.comp Units.continuous_val
  · exact h.cont.comp Units.continuous_coe_inv
theorem st_pull {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) {a : Cl x} (hn : ¬ NoSelfTwist {a}) : ¬ NoSelfTwist {pull c.toRingHom a} := by
  obtain ⟨a', ha', η, hc, hfix, hη⟩ := not_noSelfTwist hn
  rw [Multiset.mem_singleton] at ha'; subst ha'
  intro hno
  have e := hno _ (Multiset.mem_singleton_self _) (η.comp (Units.map c.toRingHom.toMonoidHom))
    (hc.comp (units_map_cont h)) (by rw [← pull_twist_char, hfix])
  apply hη; ext u
  have := DFunLike.congr_fun e (Units.map c.symm.toRingHom.toMonoidHom u)
  have hu : Units.map c.toRingHom.toMonoidHom (Units.map c.symm.toRingHom.toMonoidHom u) = u := by
    ext; simp
  simp only [MonoidHom.comp_apply, hu, MonoidHom.one_apply] at this
  rw [this]; rfl
theorem oneStepRelation_map_pull {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) (sp : Prop) (S : Multiset (Cl x)) : Gd sp S (S.map (pull c.toRingHom)) :=
  oneStepRelation_map sp S _ (fun a _ => rank_pull_class h a) fun _ _ hn => st_pull h hn
end
section
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem card_placesOver_trans (h : k ≤ k') (h' : k' ≤ k'') (v : Pl k) :
    (BaseChangeAndInduction.ov (h.trans h') v).card = ∑ b ∈ BaseChangeAndInduction.ov h v, (BaseChangeAndInduction.ov h' b).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Pl k'' => und h' a) (t := BaseChangeAndInduction.ov h v) (fun a ha => by
    rw [Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅, AutomorphicTensorProduct.placeUnder_trans h h'] at ha; exact Finset.mem_coe.2 (AutomorphicTensorProduct.mem_placesOver₅.2 ha))]
  refine Finset.sum_congr rfl fun b hb => congrArg _ ?_
  ext a; simp only [Finset.mem_filter, AutomorphicTensorProduct.mem_placesOver₅]
  exact ⟨fun x => x.2, fun x => ⟨by rw [AutomorphicTensorProduct.placeUnder_trans h h', x]; exact AutomorphicTensorProduct.mem_placesOver₅.1 hb, x⟩⟩
theorem split_down (h : k ≤ k') (h' : k' ≤ k'') (hb : ∀ v, (BaseChangeAndInduction.ov h v).card ≤ k.relfinrank k')
    (hb' : ∀ w, (BaseChangeAndInduction.ov h' w).card ≤ k'.relfinrank k'') (hpos : 0 < k'.relfinrank k'') (v : Pl k) :
    (BaseChangeAndInduction.ov (h.trans h') v).card ≤ k.relfinrank k'' ∧
      (SplitIn (h.trans h') v → SplitIn h v ∧ ∀ w, und h w = v → SplitIn h' w) := by
  have hs := card_placesOver_trans h h' v
  have hle : ∑ b ∈ BaseChangeAndInduction.ov h v, (BaseChangeAndInduction.ov h' b).card ≤ (BaseChangeAndInduction.ov h v).card * k'.relfinrank k'' := by
    simpa using Finset.sum_le_sum fun b (_ : b ∈ BaseChangeAndInduction.ov h v) => hb' b
  have hm := IntermediateField.relfinrank_mul_relfinrank h h'
  have h1 : (BaseChangeAndInduction.ov h v).card * k'.relfinrank k'' ≤ k.relfinrank k' * k'.relfinrank k'' :=
    Nat.mul_le_mul_right _ (hb v)
  refine ⟨by rw [hs, ← hm]; exact hle.trans h1, fun hsp => ?_⟩
  unfold SplitIn at hsp ⊢; rw [ncard_places_above_eq_card_ov] at hsp
  rw [hs, ← hm] at hsp
  have hc : (BaseChangeAndInduction.ov h v).card = k.relfinrank k' := by
    by_contra hne
    have : (BaseChangeAndInduction.ov h v).card < k.relfinrank k' := lt_of_le_of_ne (hb v) hne
    have := Nat.mul_lt_mul_of_pos_right this hpos
    omega
  refine ⟨by rw [ncard_places_above_eq_card_ov]; exact hc, fun w hw => ?_⟩
  rw [ncard_places_above_eq_card_ov]
  by_contra hne
  have hlt : (BaseChangeAndInduction.ov h' w).card < k'.relfinrank k'' := lt_of_le_of_ne (hb' w) hne
  have : ∑ b ∈ BaseChangeAndInduction.ov h v, (BaseChangeAndInduction.ov h' b).card < ∑ b ∈ BaseChangeAndInduction.ov h v, k'.relfinrank k'' :=
    Finset.sum_lt_sum (fun b _ => hb' b) ⟨w, AutomorphicTensorProduct.mem_placesOver₅.2 hw, hlt⟩
  simp only [Finset.sum_const, smul_eq_mul] at this
  rw [hc] at this; omega
end
end AutomorphicTensorProduct
