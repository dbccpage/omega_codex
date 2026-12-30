import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.ReducedTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

theorem unit_ind_apply (i : Fin k) (e : procyclicCosetSpace c) : edgeOrbitIndicator p c i e = if e.1 = i then 1 else 0 := rfl

theorem unit_ind_inv (i : Fin k) (x : F) :
    LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (edgeOrbitIndicator p c i) = edgeOrbitIndicator p c i := by
  ext e
  rfl

theorem unit_bd_ind (m : measureModP p (procyclicCosetSpace c)) (x : F) (i : Fin k) : measureCoboundary p m x (edgeOrbitIndicator p c i) = 0 := by
  show m (edgeOrbitIndicator p c i) - m (LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (edgeOrbitIndicator p c i)) = 0
  rw [unit_ind_inv, sub_self]

theorem proj_edgeOrbitIndicator_eq_ite (μ : measureModP p (procyclicCosetSpace c)) (i s : Fin k) :
    measureOrbitPart p c i μ (edgeOrbitIndicator p c s) = if i = s then μ (edgeOrbitIndicator p c s) else 0 := by
  show μ (edgeOrbitIndicator p c i * edgeOrbitIndicator p c s) = _
  split_ifs with h
  · subst h
    congr 1
    ext e
    show edgeOrbitIndicator p c i e * edgeOrbitIndicator p c i e = edgeOrbitIndicator p c i e
    rw [unit_ind_apply]
    split_ifs <;> simp
  · have e0 : edgeOrbitIndicator p c i * edgeOrbitIndicator p c s = 0 := by
      ext e
      show edgeOrbitIndicator p c i e * edgeOrbitIndicator p c s e = 0
      rw [unit_ind_apply, unit_ind_apply]
      split_ifs with h1 h2 <;> simp_all
    rw [e0, map_zero]
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k : ℕ} (c : Fin k → F)

theorem unit_d_ne {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (H : orthogonalProcyclicHypotheses p g a b c)
    {d : F → measureModP p (procyclicCosetSpace c)} (hd : cocyclePartsSpanCrossedMaps p c d) (s : Fin k)
    (hl : ∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) : ∃ z : F, d z (edgeOrbitIndicator p c s) ≠ 0 := by
  classical
  obtain ⟨l, ⟨hlc, hladd⟩, hls⟩ := hl
  have hSF : Surf p (⊤ : Subgroup F) := ⟨g, a, b, H.2.1⟩
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  have hC : Cyc (c s) ≤ ⊤ := le_top
  obtain ⟨w, hwc, hwp, h0, -, hw0⟩ := compatibleLevelsNonzeroClass_holds p F H.1 hSF (c s) ⊤ hT hC
    ⟨l, ⟨hlc.comp_continuous continuous_subtype_val, fun x _ y _ => hladd x y⟩, hls⟩
  obtain ⟨D, hD, hDw⟩ := levelAssembly_holds p F (Cyc (c s)) ⊤ hT hC w hwc hwp
  have hD0 : D h0 (cosetIndicatorOnQuotient p hT hC ((1 : F) : F ⧸ (⊤ : Subgroup F))) ≠ 0 := by
    rw [apply_levelIndicator_eq_of_levelPullback p hT hC (hDw ⊤ hT hC le_rfl)]
    exact hw0
  let u : F → measureModP p (procyclicCosetSpace c) := fun x => edgeMeasurePushforward p c s (D x)
  have hu : isCrossedMeasureMap p u := ⟨fun x y => by
      show edgeMeasurePushforward p c s (D (x * y)) = edgeMeasurePushforward p c s (D x) + measureSmul p x (edgeMeasurePushforward p c s (D y))
      rw [hD.1 x y, edgeMeasurePushforward_add, measurePush_measureSmul],
    fun f => hD.2 (LocallyConstant.comap (edgeOrbitInclusion c s) f)⟩
  obtain ⟨lam, m, hlm⟩ := hd.2.2 u hu
  have hone : LocallyConstant.comap (edgeOrbitInclusion c s) (edgeOrbitIndicator p c s) =
      cosetIndicatorOnQuotient p hT hC ((1 : F) : F ⧸ (⊤ : Subgroup F)) := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [levelIndicator_one_apply, if_pos (Subgroup.mem_top x)]
    show edgeOrbitIndicator p c s ⟨s, (x : F ⧸ Cyc (c s))⟩ = 1
    rw [unit_ind_apply, if_pos rfl]
  have key : u h0 (edgeOrbitIndicator p c s) = lam s * d h0 (edgeOrbitIndicator p c s) := by
    rw [hlm h0, LinearMap.add_apply, unit_bd_ind, add_zero, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, proj_edgeOrbitIndicator_eq_ite, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hu0 : u h0 (edgeOrbitIndicator p c s) ≠ 0 := by
    show D h0 (LocallyConstant.comap (edgeOrbitInclusion c s) (edgeOrbitIndicator p c s)) ≠ 0
    rw [hone]
    exact hD0
  rw [key] at hu0
  exact ⟨h0, right_ne_zero_of_mul hu0⟩
end

theorem unit_cut : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.TreeCrossingHom p := by
  intro F _ _ _ _ _ _ g a b k c H
  obtain ⟨d, hd⟩ := crossedMapsSpanModCoboundaries_holds p F g a b k c H
  obtain ⟨μ, hμ⟩ := crossedMap_restriction_of_pairwiseRestrictionH1Zero p (pairwiseCoboundary_holds p) F g a b k c H d hd
  obtain ⟨mul, ν, hs⟩ := symmetricSplitting_holds p F g a b k c H d μ hd hμ
  obtain ⟨κ, hq⟩ := quadraticDefect_of_invariantBilinearFormRankOne p (AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms.invariantBilinearFormRankOne_holds p) F g a b k c H d μ mul ν hd hμ hs
  obtain ⟨y, y', hr⟩ := quadraticDistinctRoots_holds p F g a b k c H d μ mul ν κ hd hμ hs hq
  have hT := AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.charactersFormTree_holds p F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr
  refine ⟨characterVertex p hd.1 hμ y y', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, characterOriginVertex p hd.1 hμ y y', characterTerminalVertex p hd.1 hμ y y', hT,
    characterTree_reduced_of_sw p (AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.characterTree_stoneWeierstrass_holds p) F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr, ?_⟩
  intro s hl f hf
  obtain ⟨z, hz⟩ := unit_d_ne p c H hd s hl
  set δ : ZMod p := y' s - y s with hδdef
  have hδ : δ ≠ 0 := sub_ne_zero.2 (hr s).1.symm
  have hδi : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ
  set G := characterVertexEval p hd.1 hμ y y' ((0 : ZMod p), edgeOrbitIndicator p c s) with hGdef
  have hG : ∀ e, G (characterTerminalVertex p hd.1 hμ y y' e) - G (characterOriginVertex p hd.1 hμ y y' e) = δ * edgeOrbitIndicator p c s e := by
    intro e
    show edgeCharacter p hd.1 hμ y' e ((0 : ZMod p), edgeOrbitIndicator p c s) -
      edgeCharacter p hd.1 hμ y e ((0 : ZMod p), edgeOrbitIndicator p c s) = δ * edgeOrbitIndicator p c s e
    simp only [edgeCharacter, unit_ind_apply, hδdef]
    split_ifs with h
    · rw [h]; ring
    · ring
  obtain ⟨C, hC⟩ := hT.2.2.2.2.2.1 (f - δ⁻¹ • G) (fun e => by
    show f (characterTerminalVertex p hd.1 hμ y y' e) - δ⁻¹ * G (characterTerminalVertex p hd.1 hμ y y' e) =
      f (characterOriginVertex p hd.1 hμ y y' e) - δ⁻¹ * G (characterOriginVertex p hd.1 hμ y y' e)
    linear_combination hf e - δ⁻¹ * hG e - (edgeOrbitIndicator p c s e) * hδi)
  set v0 := characterOriginVertex p hd.1 hμ y y' (baseEdge c s) with hv0
  have hact : affineFunctionAction p c d z⁻¹ ((0 : ZMod p), edgeOrbitIndicator p c s) = (d z (edgeOrbitIndicator p c s), edgeOrbitIndicator p c s) := by
    refine Prod.ext ?_ ?_
    · show 0 + d z⁻¹⁻¹ (edgeOrbitIndicator p c s) = d z (edgeOrbitIndicator p c s)
      rw [inv_inv, zero_add]
    · exact unit_ind_inv p c s _
  have hGz : G (z • v0) = d z (edgeOrbitIndicator p c s) + G v0 := by
    show edgeCharacter p hd.1 hμ y (baseEdge c s) (affineFunctionAction p c d z⁻¹ ((0 : ZMod p), edgeOrbitIndicator p c s)) =
      d z (edgeOrbitIndicator p c s) + edgeCharacter p hd.1 hμ y (baseEdge c s) ((0 : ZMod p), edgeOrbitIndicator p c s)
    have e1 : ((d z (edgeOrbitIndicator p c s), edgeOrbitIndicator p c s) : affineFunctionSpace p c) =
        d z (edgeOrbitIndicator p c s) • (((1 : ZMod p), (0 : locallyConstantModP p (procyclicCosetSpace c))) : affineFunctionSpace p c) +
          ((0 : ZMod p), edgeOrbitIndicator p c s) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [hact, e1, treeCharacter_add, treeCharacter_smul, treeCharacter_one, mul_one]
  refine ⟨z, v0, fun hfz => hz ?_⟩
  have h1 : f (z • v0) - δ⁻¹ * G (z • v0) = f v0 - δ⁻¹ * G v0 := by
    have a1 := hC (z • v0)
    have a2 := hC v0
    simp only [LocallyConstant.coe_sub, LocallyConstant.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at a1 a2
    rw [a1, a2]
  rw [hfz, hGz] at h1
  have h2 : δ⁻¹ * d z (edgeOrbitIndicator p c s) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (inv_ne_zero hδ)
  · exact h
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
