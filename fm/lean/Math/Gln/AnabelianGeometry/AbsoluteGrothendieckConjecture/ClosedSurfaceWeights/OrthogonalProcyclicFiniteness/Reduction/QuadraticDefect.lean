import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InvariantBilinearFormRankLeOne : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (i : Fin k)
      (β : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p),
      (∀ x ∈ Cyc (c i), ∀ f h, β (LocallyConstant.comap (smulContinuousMap x) f)
        (LocallyConstant.comap (smulContinuousMap x) h) = β f h) →
      ∃ κ : ZMod p, ∀ f h, β f h = κ * f (baseEdge c i) * h (baseEdge c i)

theorem measureSmul_apply {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X]
    [ContinuousConstSMul F X] (g : F) (μ : measureModP p X) (f : locallyConstantModP p X) :
    measureSmul p g μ f = μ (LocallyConstant.comap (smulContinuousMap g) f) := rfl

section glue
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  (μ : Fin k → measureModP p (procyclicCosetSpace c)) (i : Fin k)

theorem evalAtShiftedBase_add (a b : affineFunctionSpace p c) : evalAtShiftedBase p c μ (a + b) i = evalAtShiftedBase p c μ a i + evalAtShiftedBase p c μ b i := by
  simp only [evalAtShiftedBase, affineEval, Prod.fst_add, Prod.snd_add, map_add]; ring

theorem evalAtShiftedBase_smul (s : ZMod p) (a : affineFunctionSpace p c) : evalAtShiftedBase p c μ (s • a) i = s * evalAtShiftedBase p c μ a i := by
  simp only [evalAtShiftedBase, affineEval, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring

theorem evalAtShiftedBase_one : evalAtShiftedBase p c μ (1, 0) i = 1 := by simp [evalAtShiftedBase, affineEval]

theorem evalAtShiftedBase_zero_fst (f : locallyConstantModP p (procyclicCosetSpace c)) : evalAtShiftedBase p c μ (0, f) i = μ i f := by
  simp [evalAtShiftedBase, affineEval]

theorem fst_smul_one_zero_add_zero_snd (a : affineFunctionSpace p c) : a.1 • ((1 : ZMod p), (0 : locallyConstantModP p (procyclicCosetSpace c))) + (0, a.2) = a := by
  ext <;> simp

def multiplicativityDefect (mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c) (f h : locallyConstantModP p (procyclicCosetSpace c)) : ZMod p :=
  evalAtShiftedBase p c μ (mul (0, f) (0, h)) i - μ i f * μ i h

variable {c μ}
variable {d : F → measureModP p (procyclicCosetSpace c)} {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν : Fin k → ZMod p}

theorem evalAtShiftedBase_defect_smul_add (hs : isEquivariantProduct p c d μ mul ν) (α β : ZMod p) (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    evalAtShiftedBase p c μ (mul (α • (1, 0) + (0, f)) (β • (1, 0) + (0, h))) i -
      evalAtShiftedBase p c μ (α • (1, 0) + (0, f)) i * evalAtShiftedBase p c μ (β • (1, 0) + (0, h)) i =
      multiplicativityDefect p c μ i mul f h := by
  obtain ⟨hcomm, hadd, hsmul, hone, -, -⟩ := hs
  have e1 : mul (α • (1, 0) + (0, f)) (β • (1, 0) + (0, h)) =
      β • (α • (1, 0) + (0, f)) + α • (0, h) + mul (0, f) (0, h) := by
    rw [hadd, hsmul, hone, hcomm _ (0, h), hadd, hsmul, hone, hcomm (0, h) (0, f), add_assoc]
  rw [e1]
  simp only [multiplicativityDefect, evalAtShiftedBase_add, evalAtShiftedBase_smul, evalAtShiftedBase_one, evalAtShiftedBase_zero_fst]
  ring

theorem evalAtShiftedBase_mul_sub_eq_defect (hs : isEquivariantProduct p c d μ mul ν) (a b : affineFunctionSpace p c) :
    evalAtShiftedBase p c μ (mul a b) i - evalAtShiftedBase p c μ a i * evalAtShiftedBase p c μ b i = multiplicativityDefect p c μ i mul a.2 b.2 := by
  have := evalAtShiftedBase_defect_smul_add p i hs a.1 b.1 a.2 b.2
  rwa [fst_smul_one_zero_add_zero_snd, fst_smul_one_zero_add_zero_snd] at this

theorem evalAtShiftedBase_act (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (x : F) (hx : x ∈ Cyc (c i)) (a : affineFunctionSpace p c) :
    evalAtShiftedBase p c μ (affineFunctionAction p c d x a) i = evalAtShiftedBase p c μ a i := by
  have hx' : x⁻¹ ∈ Cyc (c i) := (Cyc (c i)).inv_mem hx
  show 1 * (a.1 + d x⁻¹ a.2) + μ i (LocallyConstant.comap (smulContinuousMap x⁻¹) a.2) = 1 * a.1 + μ i a.2
  rw [hμ i x⁻¹ hx', measureCoboundary, LinearMap.sub_apply, measureSmul_apply]
  ring

theorem quadraticDefect_comap_invariant (hs : isEquivariantProduct p c d μ mul ν) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (x : F) (hx : x ∈ Cyc (c i))
    (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    multiplicativityDefect p c μ i mul (LocallyConstant.comap (smulContinuousMap x) f) (LocallyConstant.comap (smulContinuousMap x) h) =
      multiplicativityDefect p c μ i mul f h := by
  have hx' : x⁻¹ ∈ Cyc (c i) := (Cyc (c i)).inv_mem hx
  have e := evalAtShiftedBase_mul_sub_eq_defect p i hs (affineFunctionAction p c d x⁻¹ (0, f)) (affineFunctionAction p c d x⁻¹ (0, h))
  rw [← hs.2.2.2.2.1, evalAtShiftedBase_act p i hμ x⁻¹ hx', evalAtShiftedBase_act p i hμ x⁻¹ hx',
    evalAtShiftedBase_act p i hμ x⁻¹ hx', evalAtShiftedBase_mul_sub_eq_defect p i hs] at e
  simp only [affineFunctionAction, inv_inv] at e
  exact e.symm

def multiplicativityDefectBilin (hs : isEquivariantProduct p c d μ mul ν) :
    locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (multiplicativityDefect p c μ i mul)
    (fun f f' h => by
      have e : ((0 : ZMod p), f + f') = (0, f) + (0, f') := by ext <;> simp
      simp only [multiplicativityDefect]
      rw [e, hs.1, hs.2.1, hs.1 _ (0, f), hs.1 _ (0, f'), evalAtShiftedBase_add, map_add]
      ring)
    (fun s f h => by
      have e : ((0 : ZMod p), s • f) = s • (0, f) := by ext <;> simp
      simp only [multiplicativityDefect]
      rw [e, hs.1, hs.2.2.1, hs.1 _ (0, f), evalAtShiftedBase_smul, map_smul, smul_eq_mul]
      ring)
    (fun f h h' => by
      have e : ((0 : ZMod p), h + h') = (0, h) + (0, h') := by ext <;> simp
      simp only [multiplicativityDefect]
      rw [e, hs.2.1, evalAtShiftedBase_add, map_add]
      ring)
    (fun s f h => by
      have e : ((0 : ZMod p), s • h) = s • (0, h) := by ext <;> simp
      simp only [multiplicativityDefect]
      rw [e, hs.2.2.1, evalAtShiftedBase_smul, map_smul, smul_eq_mul]
      ring)
end glue

theorem quadraticDefect_of_invariantBilinearFormRankOne (hb : InvariantBilinearFormRankLeOne p) : productQuadraticDefect p := by
  intro F _ _ _ _ _ _ g a b k c H d μ mul ν _ hμ hs
  have hk : ∀ i, ∃ κ : ZMod p, ∀ f h, multiplicativityDefectBilin p i hs f h = κ * f (baseEdge c i) * h (baseEdge c i) :=
    fun i => hb F g a b k c H i (multiplicativityDefectBilin p i hs) fun x hx f h => by
      simpa [multiplicativityDefectBilin] using quadraticDefect_comap_invariant p i hs hμ x hx f h
  choose κ hκ using hk
  refine ⟨κ, fun i a' b' => ?_⟩
  rw [evalAtShiftedBase_mul_sub_eq_defect p i hs]
  simpa [multiplicativityDefectBilin] using hκ i a'.2 b'.2
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
