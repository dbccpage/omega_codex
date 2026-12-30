import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.FixedOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.OpenNormalLimits

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

def edgeJumps (ho : Continuous o) (ht : Continuous t) (a : locallyConstantModP p V) : locallyConstantModP p (procyclicCosetSpace c) :=
  ⟨fun e => a (t e) - a (o e),
    (a.isLocallyConstant.comp_continuous ht).sub (a.isLocallyConstant.comp_continuous ho)⟩

theorem edgeJumps_apply (ho : Continuous o) (ht : Continuous t) (a : locallyConstantModP p V) (e : procyclicCosetSpace c) :
    edgeJumps p ho ht a e = a (t e) - a (o e) := rfl

theorem tr_wd (hT : isProfiniteTreeModP p c V o t) (A B : locallyConstantModP p V)
    (h : ∀ e, A (t e) - A (o e) = B (t e) - B (o e)) (x y : V) : A x - A y = B x - B y := by
  obtain ⟨s, hs⟩ := hT.2.2.2.2.2.1 (A - B) (fun e => by
    show A (t e) - B (t e) = A (o e) - B (o e)
    linear_combination h e)
  have hx : A x - B x = s := hs x
  have hy : A y - B y = s := hs y
  linear_combination hx - hy

theorem exists_isTreeCrossedMap (hT : isProfiniteTreeModP p c V o t) (v0 : V) :
    ∃ u, IsTreeCrossedMap p c o t v0 u ∧ isCrossedMeasureMap p u := by
  choose Af hAf using hT.2.2.2.2.2.2
  let u : F → measureModP p (procyclicCosetSpace c) := fun g =>
    { toFun := fun f => Af f (g • v0) - Af f v0
      map_add' := fun f f' => by
        have := tr_wd p hT (Af (f + f')) (Af f + Af f') (fun e => by
          rw [hAf]
          show _ = Af f (t e) + Af f' (t e) - (Af f (o e) + Af f' (o e))
          rw [LocallyConstant.add_apply]
          linear_combination -(hAf f e) - hAf f' e) (g • v0) v0
        show _ = (Af f (g • v0) - Af f v0) + (Af f' (g • v0) - Af f' v0)
        rw [this]
        show Af f (g • v0) + Af f' (g • v0) - (Af f v0 + Af f' v0) = _
        ring
      map_smul' := fun s f => by
        have := tr_wd p hT (Af (s • f)) (s • Af f) (fun e => by
          rw [hAf]
          show _ = s * Af f (t e) - s * Af f (o e)
          rw [LocallyConstant.smul_apply, smul_eq_mul, ← hAf f e]
          ring) (g • v0) v0
        rw [RingHom.id_apply, smul_eq_mul, this]
        show s * Af f (g • v0) - s * Af f v0 = _
        ring }
  have hD : IsTreeCrossedMap p c o t v0 u := by
    intro g f A hA
    show Af f (g • v0) - Af f v0 = _
    exact tr_wd p hT _ _ (fun e => by rw [hAf, hA]) _ _
  refine ⟨u, hD, fun g h => ?_, fun f => ?_⟩
  · ext f
    let B : locallyConstantModP p V := LocallyConstant.comap (smulContinuousMap g) (Af f)
    have hB : ∀ e, B (t e) - B (o e) = (LocallyConstant.comap (smulContinuousMap g) f) e := by
      intro e
      show Af f (g • t e) - Af f (g • o e) = f (g • e)
      rw [← hT.2.2.2.1, ← hT.2.2.1, hAf]
    have h1 := hD h (LocallyConstant.comap (smulContinuousMap g) f) B hB
    show Af f ((g * h) • v0) - Af f v0 = (Af f (g • v0) - Af f v0) +
      u h (LocallyConstant.comap (smulContinuousMap g) f)
    rw [h1]
    show _ = _ + (Af f (g • h • v0) - Af f (g • v0))
    rw [mul_smul]
    ring
  · show IsLocallyConstant fun g : F => Af f (g • v0) - Af f v0
    exact ((Af f).isLocallyConstant.comp_continuous (continuous_id.smul continuous_const)).sub
      (IsLocallyConstant.const _)
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
