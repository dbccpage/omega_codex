import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev locallyConstantModP (X : Type) [TopologicalSpace X] : Type := LocallyConstant X (ZMod p)
abbrev measureModP (X : Type) [TopologicalSpace X] : Type := locallyConstantModP p X →ₗ[ZMod p] ZMod p

section act
variable {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]

def smulContinuousMap (g : F) : C(X, X) := ⟨fun x => g • x, continuous_const_smul g⟩

def measureSmul (g : F) (μ : measureModP p X) : measureModP p X :=
  μ.comp (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap g))

def measureCoboundary (μ : measureModP p X) (g : F) : measureModP p X := μ - measureSmul p g μ

def isCrossedMeasureMap [TopologicalSpace F] (u : F → measureModP p X) : Prop :=
  (∀ g h, u (g * h) = u g + measureSmul p g (u h)) ∧ ∀ f, IsLocallyConstant fun g => u g f
end act

section E
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}

abbrev procyclicCosetSpace (c : Fin k → F) : Type := Σ i, F ⧸ Cyc (c i)

instance continuousConstSMulEdgeSpace (c : Fin k → F) : ContinuousConstSMul F (procyclicCosetSpace c) :=
  ⟨fun g => continuous_sigma fun i =>
    continuous_sigmaMk.comp (continuous_const_smul g : Continuous fun x : F ⧸ Cyc (c i) => g • x)⟩

def baseEdge (c : Fin k → F) (i : Fin k) : procyclicCosetSpace c := ⟨i, QuotientGroup.mk 1⟩

def edgeOrbitIndicator (c : Fin k → F) (i : Fin k) : locallyConstantModP p (procyclicCosetSpace c) where
  toFun e := if e.1 = i then 1 else 0
  isLocallyConstant :=
    (IsLocallyConstant.of_discrete (fun j : Fin k => if j = i then (1 : ZMod p) else 0)).comp_continuous
      (continuous_sigma fun _ => continuous_const)

def mulEdgeOrbitIndicator (c : Fin k → F) (i : Fin k) : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) where
  toFun f := edgeOrbitIndicator p c i * f
  map_add' f h := mul_add _ _ _
  map_smul' r f := by ext x; simp

def measureOrbitPart (c : Fin k → F) (i : Fin k) (μ : measureModP p (procyclicCosetSpace c)) : measureModP p (procyclicCosetSpace c) :=
  μ.comp (mulEdgeOrbitIndicator p c i)

def orthogonalProcyclicHypotheses (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (c : Fin k → F) : Prop :=
  ProP p F ∧ SurfSys p ⊤ g a b ∧ (∀ i, MaxCyc (c i)) ∧ (∀ i j, i ≠ j → ¬ ConjCyc (c i) (c j)) ∧
  (∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
      SurfSys p W g' a' b' → ∀ i j y y', IsLift W (c i) y → IsLift W (c j) y' → Orth p a' b' y y')

variable (c : Fin k → F)

def cocyclePartsSpanCrossedMaps (d : F → measureModP p (procyclicCosetSpace c)) : Prop :=
  isCrossedMeasureMap p d ∧ (∀ i, ¬ ∃ m : measureModP p (procyclicCosetSpace c), ∀ x, measureOrbitPart p c i (d x) = measureCoboundary p m x) ∧
  ∀ u : F → measureModP p (procyclicCosetSpace c), isCrossedMeasureMap p u → ∃ (l : Fin k → ZMod p) (m : measureModP p (procyclicCosetSpace c)),
    ∀ x, u x = ∑ i, l i • measureOrbitPart p c i (d x) + measureCoboundary p m x

def isCoboundaryOnEdgeStabilisers (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c)) : Prop :=
  ∀ i, ∀ x ∈ Cyc (c i), d x = measureCoboundary p (μ i) x

abbrev affineFunctionSpace : Type := ZMod p × locallyConstantModP p (procyclicCosetSpace c)

def affineEval (a : affineFunctionSpace p c) (s : ZMod p) (ν : measureModP p (procyclicCosetSpace c)) : ZMod p := s * a.1 + ν a.2

def evalAtShiftedBase (μ : Fin k → measureModP p (procyclicCosetSpace c)) (a : affineFunctionSpace p c) (i : Fin k) : ZMod p := affineEval p c a 1 (μ i)

def evalAtTranslatedShiftedBase (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c)) (a : affineFunctionSpace p c) (g : F)
    (i : Fin k) : ZMod p :=
  affineEval p c a 1 (d g + measureSmul p g (μ i))

def affineFunctionAction (d : F → measureModP p (procyclicCosetSpace c)) (g : F) (a : affineFunctionSpace p c) : affineFunctionSpace p c :=
  (a.1 + d g⁻¹ a.2, LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) g⁻¹) a.2)

def isEquivariantProduct (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c))
    (mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c) (ν : Fin k → ZMod p) : Prop :=
  (∀ a b, mul a b = mul b a) ∧ (∀ a b b', mul a (b + b') = mul a b + mul a b') ∧
  (∀ (s : ZMod p) a b, mul a (s • b) = s • mul a b) ∧ (∀ a, mul a (1, 0) = a) ∧
  (∀ g a b, affineFunctionAction p c d g (mul a b) = mul (affineFunctionAction p c d g a) (affineFunctionAction p c d g b)) ∧
  ∀ a b i (g : F), (mul a b).2 (g • baseEdge c i) =
    evalAtTranslatedShiftedBase p c d μ a g i * b.2 (g • baseEdge c i) + a.2 (g • baseEdge c i) * evalAtTranslatedShiftedBase p c d μ b g i +
      (1 + ν i) * a.2 (g • baseEdge c i) * b.2 (g • baseEdge c i)

def hasQuadraticDefect (μ : Fin k → measureModP p (procyclicCosetSpace c)) (mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c)
    (κ : Fin k → ZMod p) : Prop :=
  ∀ i a b, evalAtShiftedBase p c μ (mul a b) i - evalAtShiftedBase p c μ a i * evalAtShiftedBase p c μ b i =
    κ i * a.2 (baseEdge c i) * b.2 (baseEdge c i)

def isProfiniteTreeModP (V : Type) [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V) : Prop :=
  Continuous o ∧ Continuous t ∧ (∀ (g : F) e, o (g • e) = g • o e) ∧
  (∀ (g : F) e, t (g • e) = g • t e) ∧ (∀ v, (∃ e, o e = v) ∨ ∃ e, t e = v) ∧
  (∀ f : locallyConstantModP p V, (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s) ∧
  ∀ h : locallyConstantModP p (procyclicCosetSpace c), ∃ f : locallyConstantModP p V, ∀ e, f (t e) - f (o e) = h e

def isReducedTree (V : Type) [MulAction F V] (o t : procyclicCosetSpace c → V) : Prop :=
  ∀ i, (∃ x ∉ Cyc (c i), x • o (baseEdge c i) = o (baseEdge c i)) ∧
    ∃ x ∉ Cyc (c i), x • t (baseEdge c i) = t (baseEdge c i)
end E
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
