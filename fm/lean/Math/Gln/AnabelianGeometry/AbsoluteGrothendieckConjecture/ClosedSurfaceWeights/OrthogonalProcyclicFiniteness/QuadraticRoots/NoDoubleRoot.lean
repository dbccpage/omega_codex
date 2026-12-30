import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.EdgeValues

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}

def shiftedEdgeEval (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c)) (i : Fin k) (y : ZMod p)
    (h : F) (a : affineFunctionSpace p c) : ZMod p :=
  evalAtTranslatedShiftedBase p c d μ a h i + y * edgeValueAt p c i h a

def edgeEvalLinear (e : procyclicCosetSpace c) : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p where
  toFun f := f e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν : Fin k → ZMod p} {κ : Fin k → ZMod p}

theorem doubleRoot_chi_mul (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (y : ZMod p) (hy : y ^ 2 - (1 + ν i) * y - κ i = 0) (h : F) (a b : affineFunctionSpace p c) :
    shiftedEdgeEval p d μ i y h (mul a b) = shiftedEdgeEval p d μ i y h a * shiftedEdgeEval p d μ i y h b := by
  unfold shiftedEdgeEval
  rw [evalAtTranslatedShiftedBase_mul p hs hq, edgeValue_mul p hs]
  linear_combination (-(edgeValueAt p c i h a * edgeValueAt p c i h b)) * hy

theorem doubleRoot_R_mul_leibniz (hs : isEquivariantProduct p c d μ mul ν) (i : Fin k) (y : ZMod p)
    (h2 : 2 * y = 1 + ν i) (h : F) (a b : affineFunctionSpace p c) :
    edgeValueAt p c i h (mul a b) = shiftedEdgeEval p d μ i y h a * edgeValueAt p c i h b +
      edgeValueAt p c i h a * shiftedEdgeEval p d μ i y h b := by
  unfold shiftedEdgeEval
  rw [edgeValue_mul p hs]
  linear_combination (-(edgeValueAt p c i h a * edgeValueAt p c i h b)) * h2

theorem doubleRoot_chi_pow (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (y : ZMod p) (hy : y ^ 2 - (1 + ν i) * y - κ i = 0) (h : F) (a : affineFunctionSpace p c) (n : ℕ) :
    shiftedEdgeEval p d μ i y h (affineProductPow p c mul a n) = shiftedEdgeEval p d μ i y h a ^ n := by
  induction n with
  | zero => simp [affineProductPow, shiftedEdgeEval, evalAtTranslatedShiftedBase_one, edgeValue_one]
  | succ n ih =>
    show shiftedEdgeEval p d μ i y h (mul a (affineProductPow p c mul a n)) = _
    rw [doubleRoot_chi_mul p hs hq i y hy, ih]
    ring

theorem doubleRoot_R_pow_succ (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (y : ZMod p) (hy : y ^ 2 - (1 + ν i) * y - κ i = 0) (h2 : 2 * y = 1 + ν i) (h : F)
    (a : affineFunctionSpace p c) (n : ℕ) :
    edgeValueAt p c i h (affineProductPow p c mul a (n + 1)) =
      ((n : ZMod p) + 1) * shiftedEdgeEval p d μ i y h a ^ n * edgeValueAt p c i h a := by
  induction n with
  | zero =>
    show edgeValueAt p c i h (mul a (1, 0)) = _
    rw [hs.2.2.2.1 a]
    simp
  | succ n ih =>
    show edgeValueAt p c i h (mul a (affineProductPow p c mul a (n + 1))) = _
    rw [doubleRoot_R_mul_leibniz p hs i y h2, ih, doubleRoot_chi_pow p hs hq i y hy]
    push_cast
    ring

theorem doubleRoot_chi_translate_eq (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k)
    (y : ZMod p) (hy : y ^ 2 - (1 + ν i) * y - κ i = 0) (h2 : 2 * y = 1 + ν i)
    (a : affineFunctionSpace p c) (ha : supportedOnEdgeOrbit p c i a) (h : F) :
    shiftedEdgeEval p d μ i y h a = shiftedEdgeEval p d μ i y 1 a := by
  have hsup := edgeTypeSupport_pow p hs i ha p
  have hp1 : p - 1 + 1 = p := by have := (Fact.out : p.Prime).one_lt; omega
  have hR : ∀ g : F, edgeValueAt p c i g (affineProductPow p c mul a p) = 0 := by
    intro g
    have h0 : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
      rw [← Nat.cast_add_one, hp1, ZMod.natCast_self]
    have := doubleRoot_R_pow_succ p hs hq i y hy h2 g a (p - 1)
    rw [hp1, h0] at this
    rw [this]
    ring
  have h2' := snd_eq_zero_of_edgeValue_eq_zero p i hsup hR
  have hc : ∀ g : F, shiftedEdgeEval p d μ i y g (affineProductPow p c mul a p) = (affineProductPow p c mul a p).1 := by
    intro g
    simp only [shiftedEdgeEval, evalAtTranslatedShiftedBase_of_snd_eq_zero p i g _ h2', edgeValueAt, h2']
    simp
  have hp : ∀ g : F, shiftedEdgeEval p d μ i y g a = (affineProductPow p c mul a p).1 := by
    intro g
    rw [← hc g, doubleRoot_chi_pow p hs hq i y hy, ZMod.pow_card]
  rw [hp h, hp 1]

theorem mulInd_comap_mapX (i : Fin k) (x : F) (f : locallyConstantModP p (procyclicCosetSpace c)) :
    mulEdgeOrbitIndicator p c i (LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) f) =
      LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (mulEdgeOrbitIndicator p c i f) := by
  ext e
  show edgeOrbitIndicator p c i e * f (x • e) = edgeOrbitIndicator p c i (x • e) * f (x • e)
  simp only [edgeOrbitIndicator, LocallyConstant.coe_mk, smul_edge_fst]

theorem quadratic_no_double_root (hd : cocyclePartsSpanCrossedMaps p c d) (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ)
    (i : Fin k) (y : ZMod p) (hy : y ^ 2 - (1 + ν i) * y - κ i = 0) (h2 : 2 * y = 1 + ν i) :
    False := by
  apply hd.2.1 i
  refine ⟨(μ i + y • edgeEvalLinear p (baseEdge c i)).comp (mulEdgeOrbitIndicator p c i), fun x => ?_⟩
  ext f
  have ha : supportedOnEdgeOrbit p c i ((0, mulEdgeOrbitIndicator p c i f) : affineFunctionSpace p c) := by
    intro e he
    show edgeOrbitIndicator p c i e * f e = 0
    simp [edgeOrbitIndicator, he]
  have key := doubleRoot_chi_translate_eq p hs hq i y hy h2 _ ha x
  simp only [shiftedEdgeEval, evalAtTranslatedShiftedBase, affineEval, edgeValueAt, edgeCrossed_map_one p hd.1, edgeMeasureSmul_one, one_smul,
    mul_zero, zero_add, LinearMap.add_apply] at key
  simp only [measureOrbitPart, measureCoboundary, measureSmul, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hcm : (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (X := procyclicCosetSpace c) x)) f =
      LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) f := rfl
  rw [hcm, mulInd_comap_mapX]
  simp only [measureSmul, LinearMap.coe_comp, Function.comp_apply] at key
  have hcm2 : (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (X := procyclicCosetSpace c) x)) (mulEdgeOrbitIndicator p c i f) =
      LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (mulEdgeOrbitIndicator p c i f) := rfl
  rw [hcm2] at key
  have he1 : edgeEvalLinear p (baseEdge c i) (LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x)
      (mulEdgeOrbitIndicator p c i f)) = (mulEdgeOrbitIndicator p c i f) (x • baseEdge c i) := rfl
  have he2 : edgeEvalLinear p (baseEdge c i) (mulEdgeOrbitIndicator p c i f) = (mulEdgeOrbitIndicator p c i f) (baseEdge c i) := rfl
  rw [he1, he2]
  linear_combination key
end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
