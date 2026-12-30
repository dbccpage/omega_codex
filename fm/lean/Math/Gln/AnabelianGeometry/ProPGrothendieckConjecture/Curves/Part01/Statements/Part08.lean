import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {M : IntermediateField (PadicAlgCl p) Ω}
  (𝓘 : Set (Set Q)) (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q)
structure LayerWithFilledCusps where
  O : OpenSubgroup Q
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : TotallyDisconnectedSpace P]
  r : ℕ
  x : Fin (r + 2) → P
  q : O.toSubgroup →* P
  L : IntermediateField (PadicAlgCl p) Ω
  k : Ge L →* P
  fe : IsFreeProPOn₂ p x ∧ (∃ C 𝓙, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓙 L C k) ∧ ¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p
  lk : (∀ z, z ∈ L ↔ ∀ u, h u ∈ O → u.1 z = z) ∧ ∀ (u : Ge M) (v : Ge L) m, (∀ z, u.1 z = v.1 z) → q ⟨h u, m⟩ = k v
attribute [instance] LayerWithFilledCusps.p1 LayerWithFilledCusps.p2 LayerWithFilledCusps.p3 LayerWithFilledCusps.p4 LayerWithFilledCusps.p5
variable {h} (l : LayerWithFilledCusps h) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def LayerWithFilledCusps.IsNormalWithMarkedFilledCusps (a : ℕ) : Prop := l.O.toSubgroup.Normal ∧ ∃ 𝓜 ⊆ 𝓘, l.q.ker.map l.O.toSubgroup.subtype = (Subgroup.normalClosure ((· ^ p ^ a) '' ⋃₀ 𝓜)).topologicalClosure
def LayerWithFilledCusps.ActionsRelatedNearOne (R : (l.O.toSubgroup → l.O.toSubgroup) → (l.O.toSubgroup → l.O.toSubgroup) → Prop) : Prop := ∃ (T : Finset Ω) (U : OpenSubgroup E), ∀ γ : RingAut Ω, ∀ e ∈ U, (∀ z ∈ T, γ z = z) → ExtendsImageOnConstants ι π γ e →
  ∀ f f' : l.O.toSubgroup → l.O.toSubgroup, ActsByRelation h γ (fun a b => ∀ y : l.O.toSubgroup, a = y → b = f y) → (∀ y, j (f' y) = e * j y.1 * e⁻¹) → R f f'
def LayerWithFilledCusps.MarkedLevelCondition : Prop := ∀ S, FirstTwoGenerateQuotient l.x S → ∃ O ≤ S.toOpenSubgroup, ContainsCharacterBall p fun ψ : O.toSubgroup →* ℂ_[p] => l.ActionsRelatedNearOne ι j π fun f f' => ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ w (y z z' : O.toSubgroup), y = l.q w → z = l.q (f w) → z' = l.q (f' w) → ψ y = 1 → c z = c z'
def LayerWithFilledCusps.FilledLayerCondition : Prop := l.ActionsRelatedNearOne ι j π fun f f' => ∃ d, ∀ w, l.q (f' w) = d * l.q (f w) * d⁻¹
end
def OneLevelConclusion : Prop := ForAllCurveExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ l : LayerWithFilledCusps h, l.MarkedLevelCondition ι j π → l.FilledLayerCondition ι j π
def R1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (M : IntermediateField (PadicAlgCl p) Ω) (θ : Ω ≃ₐ[PadicAlgCl p] Ω) (V : ValuationSubring Ω), p ≠ 2 → Cv M ∅ → MaxProPUnramifiedKernel M ∅ p ≠ ⊤ → M.map θ = M →
  IsPlaceTrivialOnConstants (PadicAlgCl p) V → (∀ z ∈ M, θ z ∈ V ↔ z ∈ V) → (∃ n ≠ 0, ∀ z ∈ M, (θ ^ n) z = z) → ActsByRelation (.id (Ge M)) θ.toRingEquiv (fun y z => ∀ l : HomSpace p (Ge M), MaxProPUnramifiedKernel M ∅ p ≤ l.ker → (p : ℤ_[p]) ∣ (l z).toAdd - (l y).toAdd) → ∀ z ∈ M, θ z = z
def MarkedLevelLemma : Prop := ForAllCurveExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 ι h j π => MaxProPUnramifiedKernel M ∅ p ≠ ⊤ → (∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.IsNormalWithMarkedFilledCusps 𝓘 a ∧ l.FilledLayerCondition ι j π) → GeometricExtensionCompatibility ι h j π
def E1 : Prop := ForAllCurveExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 ι h j π => MaxProPUnramifiedKernel M ∅ p ≠ ⊤ → (∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.IsNormalWithMarkedFilledCusps 𝓘 a ∧ l.MarkedLevelCondition ι j π) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
def OfT : Prop := (LF → OneLevelConclusion) ∧ (HyperbolicCurves.NonabelianMapGeometricIff → R1 → MarkedLevelLemma) ∧ (OneLevelConclusion → MarkedLevelLemma → D3 → E1)
end ProPGrothendieck.CurveTowers.A
