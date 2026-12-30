import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.FinitenessFromLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.SymmetricForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}

theorem nofix_chi (hc : cocyclePartsSpanCrossedMaps p c d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (y : Fin k → ZMod p) (e : procyclicCosetSpace c)
    (h : ∀ (x : F) a, edgeCharacter p hc.1 hμ y e (affineFunctionAction p c d x⁻¹ a) = edgeCharacter p hc.1 hμ y e a) :
    False := by
  let ν : measureModP p (procyclicCosetSpace c) :=
    { toFun := fun f => edgeCharacter p hc.1 hμ y e (0, f)
      map_add' := fun f f' => by
        rw [← treeCharacter_add]
        congr 1
        simp
      map_smul' := fun s f => by
        rw [RingHom.id_apply, smul_eq_mul, ← treeCharacter_smul]
        congr 1
        simp }
  have hν : ∀ (s : ZMod p) f, edgeCharacter p hc.1 hμ y e (s, f) = s + ν f := by
    intro s f
    have e1 : ((s, f) : affineFunctionSpace p c) = s • ((1, 0) : affineFunctionSpace p c) + (0, f) := by simp
    rw [e1, treeCharacter_add, treeCharacter_smul, treeCharacter_one, mul_one]
    rfl
  have hd : ∀ (x : F) f, d x f = ν f - ν (LocallyConstant.comap (smulContinuousMap x) f) := by
    intro x f
    have h1 := h x (0, f)
    simp only [affineFunctionAction, inv_inv] at h1
    rw [hν, hν] at h1
    linear_combination h1
  apply hc.2.1 e.1
  refine ⟨measureOrbitPart p c e.1 ν, fun x => ?_⟩
  ext f
  have hcomm : edgeOrbitIndicator p c e.1 * LocallyConstant.comap (smulContinuousMap x) f =
      LocallyConstant.comap (smulContinuousMap x) (edgeOrbitIndicator p c e.1 * f) := by
    ext e'
    rfl
  show d x (edgeOrbitIndicator p c e.1 * f) = ν (edgeOrbitIndicator p c e.1 * f) -
    ν (edgeOrbitIndicator p c e.1 * LocallyConstant.comap (smulContinuousMap x) f)
  rw [hd, hcomm]

theorem characterTree_exists_smul_ne (hc : cocyclePartsSpanCrossedMaps p c d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (y y' : Fin k → ZMod p)
    (v : characterVertex p hc.1 hμ y y') : ∃ z : F, z • v ≠ v := by
  by_contra hno
  push Not at hno
  have h1 : ∀ (x : F) a, v.1 (affineFunctionAction p c d x⁻¹ a) = v.1 a := fun x a => by
    rw [← characterVertex_smul_val, hno x]
  obtain ⟨v, hv⟩ := v
  rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact nofix_chi p hc hμ y e h1
  · exact nofix_chi p hc hμ y' e h1
end

theorem character_tree_reduced_no_fixed_vertex : TreeReducedNoFixedVertex p := by
  intro F _ _ _ _ _ _ g a b k c H
  obtain ⟨d, hd⟩ := crossedMapsSpanModCoboundaries_holds p F g a b k c H
  obtain ⟨μ, hμ⟩ := crossedMap_restriction_of_pairwiseRestrictionH1Zero p (pairwiseCoboundary_holds p) F g a b k c H d hd
  obtain ⟨mul, ν, hs⟩ := symmetricSplitting_holds p F g a b k c H d μ hd hμ
  obtain ⟨κ, hq⟩ := quadraticDefect_of_invariantBilinearFormRankOne p (AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms.invariantBilinearFormRankOne_holds p) F g a b k c H d μ mul ν hd hμ hs
  obtain ⟨y, y', hr⟩ := quadraticDistinctRoots_holds p F g a b k c H d μ mul ν κ hd hμ hs hq
  exact ⟨characterVertex p hd.1 hμ y y', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, characterOriginVertex p hd.1 hμ y y', characterTerminalVertex p hd.1 hμ y y',
    AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.charactersFormTree_holds p F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr,
    characterTree_reduced_of_sw p (AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree.characterTree_stoneWeierstrass_holds p) F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr,
    characterTree_exists_smul_ne p hd hμ y y'⟩
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
