import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section gen
variable {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]

theorem measureTranslate_smul (x : F) (s : ZMod p) (μ : measureModP p X) : measureSmul p x (s • μ) = s • measureSmul p x μ := rfl

theorem measure_coboundary_add (m m' : measureModP p X) (x : F) : measureCoboundary p (m + m') x = measureCoboundary p m x + measureCoboundary p m' x := by
  have h : measureSmul p x (m + m') = measureSmul p x m + measureSmul p x m' := rfl
  simp only [measureCoboundary, h]; abel

theorem measure_coboundary_smul (s : ZMod p) (m : measureModP p X) (x : F) : measureCoboundary p (s • m) x = s • measureCoboundary p m x := by
  simp only [measureCoboundary, measureTranslate_smul, smul_sub]

theorem measureTranslate_mul (x y : F) (μ : measureModP p X) : measureSmul p (x * y) μ = measureSmul p x (measureSmul p y μ) := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (x * y)) f) =
    μ (LocallyConstant.comap (smulContinuousMap y) (LocallyConstant.comap (smulContinuousMap x) f))
  congr 1
  ext z
  simp [LocallyConstant.coe_comap, smulContinuousMap, mul_smul]

theorem measureTranslate_one (μ : measureModP p X) : measureSmul p (1 : F) μ = μ := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (1 : F)) f) = μ f
  congr 1
  ext z
  simp [LocallyConstant.coe_comap, smulContinuousMap]

theorem measureTranslate_apply (x : F) (μ : measureModP p X) (f : locallyConstantModP p X) :
    measureSmul p x μ f = μ (LocallyConstant.comap (smulContinuousMap x) f) := rfl
end gen

section alg
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

theorem measurePart_add (i : Fin k) (μ ν : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (μ + ν) = measureOrbitPart p c i μ + measureOrbitPart p c i ν := rfl

theorem measurePart_sub (i : Fin k) (μ ν : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (μ - ν) = measureOrbitPart p c i μ - measureOrbitPart p c i ν := rfl

theorem measurePart_zero (i : Fin k) : measureOrbitPart p c i 0 = 0 := rfl

theorem measurePart_smul (i : Fin k) (s : ZMod p) (μ : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (s • μ) = s • measureOrbitPart p c i μ := rfl

theorem measurePart_sum (i : Fin k) (μ : Fin k → measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (∑ j, μ j) = ∑ j, measureOrbitPart p c i (μ j) := by
  ext f
  simp [measureOrbitPart, LinearMap.sum_apply]

theorem measurePart_idem (i : Fin k) (μ : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (measureOrbitPart p c i μ) = measureOrbitPart p c i μ := by
  rw [measureProj_eq_push_res p c i (measureOrbitPart p c i μ), measureProj_eq_push_res p c i μ, edgeMeasureRestrict_pushforward]

theorem measurePart_measurePart_of_ne (i j : Fin k) (h : j ≠ i) (μ : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (measureOrbitPart p c j μ) = 0 := by
  rw [measureProj_eq_push_res p c i, measureProj_eq_push_res p c j μ, res_push_ne p c i j h]
  rfl

theorem measurePart_measureTranslate (i : Fin k) (x : F) (μ : measureModP p (procyclicCosetSpace c)) :
    measureOrbitPart p c i (measureSmul p x μ) = measureSmul p x (measureOrbitPart p c i μ) := by
  rw [measureProj_eq_push_res, measureProj_eq_push_res, measureRes_measureSmul, measurePush_measureSmul]

theorem measurePart_coboundary (i : Fin k) (m : measureModP p (procyclicCosetSpace c)) (x : F) :
    measureOrbitPart p c i (measureCoboundary p m x) = measureCoboundary p (measureOrbitPart p c i m) x := by
  simp only [measureCoboundary]
  rw [measurePart_sub, measurePart_measureTranslate]
end alg

theorem crossedMap_eq_sum_parts_add_coboundary {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) {k : ℕ}
    (c : Fin k → F) (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (hM : ∀ s, MaxCyc (c s)) :
    ∃ d : F → measureModP p (procyclicCosetSpace c), ∀ u : F → measureModP p (procyclicCosetSpace c), isCrossedMeasureMap p u →
      ∃ (l : Fin k → ZMod p) (m : measureModP p (procyclicCosetSpace c)),
        ∀ x, u x = ∑ i, l i • measureOrbitPart p c i (d x) + measureCoboundary p m x := by
  choose D _ _ hDs using fun i => crossedMapsSingleClass_holds p F g a b (c i) hP hS (hM i)
  refine ⟨fun x => ∑ i, edgeMeasurePushforward p c i (D i x), fun u hu => ?_⟩
  have hui : ∀ i, isCrossedMeasureMap p (fun x => edgeMeasureRestrict p c i (u x)) := fun i =>
    ⟨fun x y => by simp only [hu.1 x y, edgeMeasureRestrict_add, measureRes_measureSmul], fun f => hu.2 (edgeZeroExtension p c i f)⟩
  choose l m hlm using fun i => hDs i _ (hui i)
  refine ⟨l, ∑ i, edgeMeasurePushforward p c i (m i), fun x => ?_⟩
  show u x = ∑ i, l i • measureOrbitPart p c i (∑ j, edgeMeasurePushforward p c j (D j x)) +
    measureCoboundary p (∑ i, edgeMeasurePushforward p c i (m i)) x
  simp only [measureProj_sum_push]
  have e2 : ∀ i, edgeMeasurePushforward p c i (edgeMeasureRestrict p c i (u x)) =
      l i • edgeMeasurePushforward p c i (D i x) + measureCoboundary p (edgeMeasurePushforward p c i (m i)) x := by
    intro i
    have h' : edgeMeasureRestrict p c i (u x) = l i • D i x + measureCoboundary p (m i) x := hlm i x
    rw [h', edgeMeasurePushforward_add, edgeMeasurePushforward_smul, edgeMeasurePushforward_coboundary]
  conv_lhs => rw [← sum_push_res p c (u x)]
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, edgeMeasure_coboundary_sum]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
