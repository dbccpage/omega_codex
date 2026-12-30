import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.CrossedMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.ProductSplitting

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}

theorem tr_E_orb (c : Fin k → F) : Finite (orbitRel.Quotient F (procyclicCosetSpace c)) := by
  refine Finite.of_surjective (fun i : Fin k => vertexOrbitClass F (baseEdge c i)) ?_
  intro ω
  obtain ⟨e, rfl⟩ := Quotient.exists_rep ω
  refine ⟨e.1, ?_⟩
  have := orbitClass_smul F (Quotient.out e.2) (baseEdge c e.1)
  rw [← edge_eq_out_smul_baseEdge c e] at this
  exact this.symm

variable {c : Fin k → F} {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

def tr_ev (hT : isProfiniteTreeModP p c V o t) (x y : V) : measureModP p (procyclicCosetSpace c) where
  toFun f := Classical.choose (hT.2.2.2.2.2.2 f) x - Classical.choose (hT.2.2.2.2.2.2 f) y
  map_add' f f' := by
    have hA := fun h => Classical.choose_spec (hT.2.2.2.2.2.2 h)
    have := tr_wd p hT (Classical.choose (hT.2.2.2.2.2.2 (f + f')))
      (Classical.choose (hT.2.2.2.2.2.2 f) + Classical.choose (hT.2.2.2.2.2.2 f')) (fun e => by
        rw [hA, LocallyConstant.add_apply, LocallyConstant.add_apply, LocallyConstant.add_apply,
          ← hA f e, ← hA f' e]
        ring) x y
    rw [this, LocallyConstant.add_apply, LocallyConstant.add_apply]
    ring
  map_smul' s f := by
    have hA := fun h => Classical.choose_spec (hT.2.2.2.2.2.2 h)
    have := tr_wd p hT (Classical.choose (hT.2.2.2.2.2.2 (s • f)))
      (s • Classical.choose (hT.2.2.2.2.2.2 f)) (fun e => by
        rw [hA, LocallyConstant.smul_apply, LocallyConstant.smul_apply, LocallyConstant.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hA f e]
        ring) x y
    rw [this, LocallyConstant.smul_apply, LocallyConstant.smul_apply, RingHom.id_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring

theorem tr_ev_spec (hT : isProfiniteTreeModP p c V o t) (x y : V) (f : locallyConstantModP p (procyclicCosetSpace c)) (A : locallyConstantModP p V)
    (hA : ∀ e, A (t e) - A (o e) = f e) : tr_ev p hT x y f = A x - A y :=
  tr_wd p hT _ _ (fun e => by rw [Classical.choose_spec (hT.2.2.2.2.2.2 f), hA]) x y

theorem tr_ev_inv (hT : isProfiniteTreeModP p c V o t) (x y : V) (g : F) (hx : g • x = x) (hy : g • y = y)
    (f : locallyConstantModP p (procyclicCosetSpace c)) :
    tr_ev p hT x y (LocallyConstant.comap (smulContinuousMap g) f) = tr_ev p hT x y f := by
  let A := Classical.choose (hT.2.2.2.2.2.2 f)
  have hA : ∀ e, A (t e) - A (o e) = f e := Classical.choose_spec (hT.2.2.2.2.2.2 f)
  rw [tr_ev_spec p hT x y _ (LocallyConstant.comap (smulContinuousMap g) A) (fun e => by
    show A (g • t e) - A (g • o e) = f (g • e)
    rw [← hT.2.2.2.1, ← hT.2.2.1, hA]), tr_ev_spec p hT x y f A hA]
  show A (g • x) - A (g • y) = _
  rw [hx, hy]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
