import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.AffineTarget
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
def ConditionalCoreStatement (R : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Prop) : Prop :=
  AP' fun p _ X Q _ _ A _ _ _ A₀ A₁ φ => R p X Q A → ∀ N, A.IsIntertwinedPairGroup A₀ φ N → MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0 → ∃ θ, A₁.Im A θ
def N0k : Prop := ConditionalCoreStatement fun p _ _ Q _ _ A => (∃ V, A.IsCuspPlace V) ∧ ∃ N : OpenSubgroup Q, ∀ O ≤ N.toSubgroup, ∀ r (x : Fin (r + 1) → Q), SubgroupLayerCondition O → 1 ≤ r → Fr p O x → CurveLayerCondition A O
def N0a : Prop := ConditionalCoreStatement fun _ _ _ _ _ _ A => ∃ V, A.IsCuspPlace V
def N0p : Prop := ConditionalCoreStatement fun _ _ _ _ _ _ _ => True
def DeepLayersSatisfyLayerCondition : Prop := ForAllDeepCharacteristicLayers fun _ _ _ _ _ _ A O _ _ => CurveLayerCondition A O
def OneOfThreeCases (u c : Prop) : Prop := N0 ∧ u ∨ N0a ∧ c ∨ N0p
def NBg : Prop := AB' fun p _ K Ω Q _ _ _ _ _ M C h => ∀ (k P : Type) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  (L : IntermediateField K Ω) D (g : ProPGrothendieck.Ge L →* P) (φ : P →* Q) (N : Subgroup (MulAut P × MulAut Q)), ProPGrothendieck.IsSubPadic p k → GaloisHomCondition p D g → OneOfThreeCases (HasNonconstantProPUnit p M C) (MaxProPUnramifiedKernel M C p ≠ MaxProPUnramifiedKernel M ∅ p) → Continuous φ → (∃ a b, φ (a * b) ≠ φ (b * a)) →
  (∀ n ∈ N, Continuous n.1 ∧ Continuous n.2 ∧ ∀ u, φ (n.1 u) = n.2 (φ u)) → MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0 →
  (∀ U : OpenSubgroup Q, ∃ S : Finset Ω, ∀ (s : Ω ≃ₐ[k] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ z ∈ S, s z = z) → CarriesHomTo s g (κ ∘ g) → CarriesHomTo s h (κ' ∘ h) →
    ∀ n ∈ N, ∃ q ∈ U, (κ * n.1 * κ⁻¹, MulAut.conj q * (κ' * n.2 * κ'⁻¹)) ∈ N) → ∃ θ : Ω ≃ₐ[K] Ω, CarriesHomTo θ (φ ∘ g) h
def NUg : Prop := ForAllEquivariantMaps fun u c i g => OneOfThreeCases u c → i → g
def NZg : Prop := ForAllCentralizersOfCurves fun u c i g => OneOfThreeCases u c → i → g
def OfC : Prop := (CharactersCocyclesFromValues ∧ FreeLineConnected ∧ RestrictionCompositionFormRules ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) → (MarkingStatement → KernelDimension → PointwiseDichotomy → NZ' → N5 → BadLayerStatement → MapOfEqualKernels → AU' → N0k) ∧ (N0k → (FormZerosStatement → N0) ∧ (DeepLayersSatisfyLayerCondition → N0a)) ∧ (UB' → NZg) ∧ (GroupInvariantUnderConstantChange → UB' → NBg) ∧ (UB' → NBg → NUg)
theorem geometric_statements_implications (u : NUg) (z : NZg) : (N0 → UnitInfiniteImageGeometric ∧ CentralizerGeometricOfUnit) ∧ (N0a → OpenTargetMapsGeometric ∧ OpenCurveCentralizerGeometric) ∧ (N0p → NN ∧ CentralizerGeometric) := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · intro p _ k K Ω E _ _ _ _ _ _ _ _ L L' C C' _ _ _ _ φ j a b c d e f g h i l m o
    exact u p k K Ω E L L' C C' φ j a b c d e f g h i l m (.inl ⟨n, o⟩)
  · intro p _ Ω Q _ _ _ _ _ _ _ _ _ M C h N y S a b c d e f g i o
    exact z p Ω Q M C h N y S a b c d e f g i (.inl ⟨n, o⟩)
  · intro p _ k K Ω E _ _ _ _ _ _ _ _ L L' C C' _ _ _ _ φ j a b c d e f g h i l m o
    exact u p k K Ω E L L' C C' φ j a b c d e f g h i l m (.inr (.inl ⟨n, o⟩))
  · intro p _ Ω Q _ _ _ _ _ _ _ _ _ M C h N y S a b c d e f g i o
    exact z p Ω Q M C h N y S a b c d e f g i (.inr (.inl ⟨n, o⟩))
  · intro p _ k K Ω E _ _ _ _ _ _ _ _ L L' C C' _ _ _ _ φ j a b c d e f g h i l m
    exact u p k K Ω E L L' C C' φ j a b c d e f g h i l m (.inr (.inr n))
  · intro p _ Ω Q _ _ _ _ _ _ _ _ _ M C h N y S a b c d e f g i
    exact z p Ω Q M C h N y S a b c d e f g i (.inr (.inr n))
end ProPGrothendieck.HyperbolicCurves
