import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k : ℕ} (c : Fin k → F)

theorem exists_cocycle_indicator_ne_zero {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b)
    {d : F → measureModP p (procyclicCosetSpace c)} (hd : cocyclePartsSpanCrossedMaps p c d) (s : Fin k)
    (hl : ∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) : ∃ z : F, d z (edgeOrbitIndicator p c s) ≠ 0 := by
  classical
  obtain ⟨l, ⟨hlc, hladd⟩, hls⟩ := hl
  have hSF : Surf p (⊤ : Subgroup F) := ⟨g, a, b, hS⟩
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  have hC : Cyc (c s) ≤ ⊤ := le_top
  obtain ⟨w, hwc, hwp, h0, -, hw0⟩ := compatibleLevelsNonzeroClass_holds p F hP hSF (c s) ⊤ hT hC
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

theorem crossingHomNeZero_of_treeCocycleSpans (hC : TreeCocycleSpans p) (hF : CoboundaryFixesVertex p) : CrossingHomNeZero p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN s hl f hf
  obtain ⟨⟨u, hu, huc⟩, -⟩ := hF F k c V o t hP hT (o (baseEdge c s))
  obtain ⟨z, hz⟩ := exists_cocycle_indicator_ne_zero p c hP hS (hC F g a b k c V o t hP hS hT hM hN _ u hu huc) s hl
  rw [hu z _ f hf] at hz
  exact ⟨z, _, sub_ne_zero.1 hz⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
