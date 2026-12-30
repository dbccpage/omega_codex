import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupRigidity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem existsTreeNoPartCoboundary_of_characterTree : ExistsTreeNoPartCoboundary p := by
  intro F _ _ _ _ _ _ g a b k c H
  obtain ⟨d, hd⟩ := crossedMapsSpanModCoboundaries_holds p F g a b k c H
  obtain ⟨μ, hμ⟩ := crossedMap_restriction_of_pairwiseRestrictionH1Zero p (pairwiseCoboundary_holds p) F g a b k c H d hd
  obtain ⟨mul, ν, hs⟩ := symmetricSplitting_holds p F g a b k c H d μ hd hμ
  obtain ⟨κ, hq⟩ := quadraticDefect_of_invariantBilinearFormRankOne p (AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms.invariantBilinearFormRankOne_holds p) F g a b k c H d μ mul ν hd hμ hs
  obtain ⟨y, y', hr⟩ := quadraticDistinctRoots_holds p F g a b k c H d μ mul ν κ hd hμ hs hq
  refine ⟨characterVertex p hd.1 hμ y y', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, characterOriginVertex p hd.1 hμ y y', characterTerminalVertex p hd.1 hμ y y',
    AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.charactersFormTree_holds p F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr,
    characterTree_reduced_of_sw p (AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.characterTree_stoneWeierstrass_holds p) F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr, ?_⟩
  rintro v0 u hu s ⟨m, hm⟩
  have hlin : (∀ a a', v0.1 (a + a') = v0.1 a + v0.1 a') ∧ (∀ (r : ZMod p) a, v0.1 (r • a) = r * v0.1 a) ∧
      v0.1 (1, 0) = 1 := by
    rcases v0.2 with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [← he] <;>
      exact ⟨treeCharacter_add p hd.1 hμ _ e, treeCharacter_smul p hd.1 hμ _ e, treeCharacter_one p hd.1 hμ _ e⟩
  let n0 : measureModP p (procyclicCosetSpace c) :=
    { toFun := fun f => v0.1 (0, edgeOrbitIndicator p c s * f)
      map_add' := fun f f' => by rw [← hlin.1, Prod.mk_add_mk, add_zero, mul_add]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, smul_eq_mul, ← hlin.2.1, Prod.smul_mk, smul_zero, mul_smul_comm] }
  refine hd.2.1 s ⟨(y' s - y s) • m + n0, fun x => LinearMap.ext fun f => ?_⟩
  have h1 := hu x ((y' s - y s) • (edgeOrbitIndicator p c s * f)) (characterVertexEval p hd.1 hμ y y' (0, edgeOrbitIndicator p c s * f))
    fun e => by
      change edgeCharacter p hd.1 hμ y' e _ - edgeCharacter p hd.1 hμ y e _ = (y' s - y s) * (edgeOrbitIndicator p c s e * f e)
      rw [treeCharacter_sub_treeCharacter]
      change _ * (edgeOrbitIndicator p c s e * f e) = _
      rw [unit_ind_apply]
      split_ifs with h
      · rw [h]
      · simp
  have h2 : affineFunctionAction p c d x⁻¹ (0, edgeOrbitIndicator p c s * f) = d x (edgeOrbitIndicator p c s * f) • ((1 : ZMod p), 0) +
      (0, edgeOrbitIndicator p c s * LocallyConstant.comap (smulContinuousMap x) f) := by
    refine Prod.ext ?_ ?_
    · change 0 + d x⁻¹⁻¹ _ = _
      simp
    · change LocallyConstant.comap (smulContinuousMap x⁻¹⁻¹) _ = _
      rw [inv_inv]
      ext e
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      rfl
  change _ = v0.1 (affineFunctionAction p c d x⁻¹ (0, edgeOrbitIndicator p c s * f)) - v0.1 (0, edgeOrbitIndicator p c s * f) at h1
  rw [h2, hlin.1, hlin.2.1, hlin.2.2, map_smul, smul_eq_mul] at h1
  have h3 : u x (edgeOrbitIndicator p c s * f) = m f - m (LocallyConstant.comap (smulContinuousMap x) f) :=
    LinearMap.congr_fun (hm x) f
  change d x (edgeOrbitIndicator p c s * f) = ((y' s - y s) * m f + v0.1 (0, edgeOrbitIndicator p c s * f)) -
    ((y' s - y s) * m (LocallyConstant.comap (smulContinuousMap x) f) +
      v0.1 (0, edgeOrbitIndicator p c s * LocallyConstant.comap (smulContinuousMap x) f))
  rw [h3] at h1
  linear_combination -h1
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupRigidity
