import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgeCollapse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.CrossedMap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

def jumpLinearMap (ho : Continuous o) (ht : Continuous t) : locallyConstantModP p V →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) where
  toFun := edgeJumps p ho ht
  map_add' a b := by
    ext e
    simp only [edgeJumps_apply, LocallyConstant.add_apply]
    ring
  map_smul' r a := by
    ext e
    simp only [edgeJumps_apply, LocallyConstant.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def pt_lam (ho : Continuous o) (ht : Continuous t) (v0 : V) (μ : measureModP p (procyclicCosetSpace c)) :
    locallyConstantModP p V →ₗ[ZMod p] ZMod p :=
  LocallyConstant.evalₗ (ZMod p) v0 + μ.comp (jumpLinearMap p ho ht)

theorem pt_lam_apply (ho : Continuous o) (ht : Continuous t) (v0 : V) (μ : measureModP p (procyclicCosetSpace c)) (A : locallyConstantModP p V) :
    pt_lam p ho ht v0 μ A = A v0 + μ (edgeJumps p ho ht A) := rfl

theorem pt_lam_one (ho : Continuous o) (ht : Continuous t) (v0 : V) (μ : measureModP p (procyclicCosetSpace c)) :
    pt_lam p ho ht v0 μ 1 = 1 := by
  rw [pt_lam_apply]
  have : edgeJumps p ho ht (1 : locallyConstantModP p V) = 0 := by
    ext e
    simp [edgeJumps_apply]
  rw [this, map_zero, add_zero]
  rfl

theorem pt_lam_inv (hT : isProfiniteTreeModP p c V o t) (v0 : V) (u : F → measureModP p (procyclicCosetSpace c)) (hu : IsTreeCrossedMap p c o t v0 u)
    (s : Fin k) (μ : measureModP p (procyclicCosetSpace c)) (hμ : ∀ g, measureOrbitPart p c s (u g) = measureCoboundary p μ g) (A : locallyConstantModP p V)
    (hA : ∀ z : procyclicCosetSpace c, z.1 ≠ s → A (t z) = A (o z)) (g : F) :
    pt_lam p hT.1 hT.2.1 v0 μ (LocallyConstant.comap (smulContinuousMap g) A) = pt_lam p hT.1 hT.2.1 v0 μ A := by
  rw [pt_lam_apply, pt_lam_apply]
  have h1 : edgeJumps p hT.1 hT.2.1 (LocallyConstant.comap (smulContinuousMap g) A) =
      LocallyConstant.comap (smulContinuousMap g) (edgeJumps p hT.1 hT.2.1 A) := by
    ext z
    show A (g • t z) - A (g • o z) = A (t (g • z)) - A (o (g • z))
    rw [hT.2.2.2.1, hT.2.2.1]
  have h2 : u g (edgeJumps p hT.1 hT.2.1 A) = A (g • v0) - A v0 := hu g _ A fun e => rfl
  have h3 : edgeOrbitIndicator p c s * edgeJumps p hT.1 hT.2.1 A = edgeJumps p hT.1 hT.2.1 A := by
    ext z
    show (if z.1 = s then (1 : ZMod p) else 0) * (A (t z) - A (o z)) = A (t z) - A (o z)
    split_ifs with hz
    · ring
    · rw [hA z hz]
      ring
  have h4 := congrArg (fun m : measureModP p (procyclicCosetSpace c) => m (edgeJumps p hT.1 hT.2.1 A)) (hμ g)
  change u g (edgeOrbitIndicator p c s * edgeJumps p hT.1 hT.2.1 A) =
    μ (edgeJumps p hT.1 hT.2.1 A) - μ (LocallyConstant.comap (smulContinuousMap g) (edgeJumps p hT.1 hT.2.1 A)) at h4
  rw [h3] at h4
  rw [h1]
  show A (g • v0) + _ = _
  linear_combination h4 - h2
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
