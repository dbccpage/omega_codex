import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.NebentypusAuxiliaryPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.HidaControlLevel
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}

theorem not_in_union_of_not_in {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  rintro ⟨v, hv, hov⟩
  rcases hv with hv | hv
  · exact hw ⟨v, hv, hov⟩
  · simp [Datum.AuxiliaryPlaceSet₂] at hv

theorem normDetCharacter_congr {u v : FiniteAdelicGL₁₁ D} (h : ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w u = atW D w v) : normDetCharacter D u = normDetCharacter D v := by
  unfold normDetCharacter
  refine finprod_congr fun w => finprod_congr fun hw => ?_
  rw [h w hw]

theorem part {cc : ℕ}
    (hmul : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v)
    (x : FiniteAdelicGL₁₁ D) (hx : ∀ w, atW D w x ∈ LocalLevelSubgroup f0 cc hmul w) (s : Finset (RamanujanSelberg.Pl D.K)) :
    ∃ z ∈ nebentypusKernel f0 cc hmul, ∀ u, atW D u z = if u ∈ s then atW D u x else 1 := by
  classical
  refine Finset.induction_on s ⟨1, one_mem _, fun u => by simp⟩ ?_
  intro a s ha ih
  obtain ⟨z, hz, hzu⟩ := ih
  refine ⟨z * ArtinGaloisProofs.DoubleCosetLeftReps.loc a D.N (atW D a x), mul_mem hz (hx a), fun u => ?_⟩
  rw [map_mul, hzu u]
  by_cases hua : u = a
  · subst hua
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, if_neg ha, if_pos (Finset.mem_insert_self _ _), one_mul]
  · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hua, mul_one]
    simp [Finset.mem_insert, hua]

theorem twistIsAction_invNebentypus (W0 : BasicWeightData D) {cc : ℕ} (hcc : 1 ≤ cc)
    (hmul : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) :
    TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => invNebentypusAtWeightPoint f0 u.1) := by
  apply ArtinGaloisProofs.TwistedLevelAction.twIsAct_of
  · intro u y hy
    exact ArtinGalois.Fam.descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds hcc u.2) y hy
  · funext w; simp [pPart]
  · intro u v; funext w; simp [pPart]
  · simpa using eps_one hmul
  · intro u v; exact hmul u.1 u.2 v.1 v.2

theorem descendedBasicLattice_full (W0 : BasicWeightData D) : FullO2 c (DescendedBasicLattice c W0) :=
  ⟨ArtinGaloisProofs.EigenspaceEmbedding.latticeBaseChangeMap_injective₂ (c := c) (W0 := W0), ArtinGaloisProofs.EigenspaceEmbedding.range_latticeBaseChangeMap (c := c) (W0 := W0)⟩

set_option maxHeartbeats 800000 in
theorem level (hyp226 : D.Neat) (hfin : IsOfFinOrder χ.μ) (hE : EvS χ 0 f0) {cc : ℕ} (hcc : 1 ≤ cc)
    (hmul : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) :
    ∃ (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧ U' ≤ LevelSubgroup D 0 cc ∧ ∀ u ∈ U', invNebentypusAtWeightPoint f0 u = 1 := by
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D 0 cc hcc).1
  let U' : Subgroup (FiniteAdelicGL₁₁ D) := ⨅ w, (LocalLevelSubgroup f0 cc hmul w).comap (atW D w)
  have hU' : ∀ x, x ∈ U' ↔ ∀ w, atW D w x ∈ LocalLevelSubgroup f0 cc hmul w := fun x => by simp [U', Subgroup.mem_iInf]
  have hP : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' (fun w => LocalLevelSubgroup f0 cc hmul w) := by
    refine ⟨fun g => ?_, ?_⟩
    · rw [hU']
      refine forall_congr' fun w => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
      rintro ⟨h, hh, he⟩
      have : atW D w g = h := Units.ext he.symm
      rw [this]
      exact hh
    · refine Filter.eventually_cofinite.2 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) 0).subset fun w hw => ?_)
      by_contra hb
      refine hw (localLevelSubgroup_eq_KO_of_not_in hcc hmul w fun ⟨v, hv, hov⟩ => hb ⟨v, ?_, hov⟩)
      rcases hv with hv | hv
      · exact Or.inl (Or.inl hv)
      · exact Or.inr hv
  refine ⟨U', fun w => LocalLevelSubgroup f0 cc hmul w, ⟨hP, ?_, fun w hw => localLevelSubgroup_eq_KO_of_not_in hcc hmul w (not_in_union_of_not_in hw), fun w => ?_, ?_⟩, ?_, ?_⟩
  · refine (ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) 0).subset ?_
    rintro w ⟨v, hv, hov⟩
    exact ⟨v, Or.inl (Or.inl hv), hov⟩
  · have ho : IsOpen (LocalLevelSubgroup f0 cc hmul w : Set (GL (Fin D.N) (w.adicCompletion D.K))) :=
      Subgroup.isOpen_of_mem_nhds _ (g := 1) (near hfin hE hcc hmul w)
    refine ⟨ho, (ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO (v := w) (n := D.N)).2.of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ ho) ?_⟩
    intro g hg
    have h := ArtinGaloisProofs.ProductLevelGenEigenspace.inLocalLevelSubgroup_mem_integralGL ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).1 hg.1)
    exact ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.1 i j),
      fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.2 i j)⟩
  · obtain ⟨w, hw, ht⟩ := hyp226
    exact ⟨w, fun k hk => ht k (((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w k).1 hk.1).1 hw)⟩
  · intro x hx
    rw [← SetLike.mem_coe, hset]
    intro w
    exact (ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w _).1 ((hU' x).1 hx w).1
  · intro x hx
    have hfP := ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)
    obtain ⟨z, hz, hzu⟩ := part hmul x ((hU' x).1 hx) hfP.toFinset
    have hW : normDetCharacter D x = normDetCharacter D z :=
      normDetCharacter_congr fun w hw => by rw [hzu w, if_pos (hfP.mem_toFinset.2 hw)]
    have hL : logLowerBlockDet D 0 x = logLowerBlockDet D 0 z := dn0 _ _
    have e : invNebentypusAtWeightPoint f0 x = invNebentypusAtWeightPoint f0 z := by
      unfold invNebentypusAtWeightPoint
      rw [hW, hL]
    rw [e]
    exact hz.2

end ArtinGaloisProofs.HidaControlLevel
