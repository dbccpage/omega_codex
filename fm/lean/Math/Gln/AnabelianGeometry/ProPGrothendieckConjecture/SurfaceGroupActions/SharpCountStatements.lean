import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction
def SharpCount₂ : Prop := NodalCurveReduction.ForAllGraphQuotients fun p _ _ _ A G Z q r => ∀ m : ℕ, IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A G Z q r p → Nat.card G = p ^ m → Z.eu = m - 2 →
  (∀ η, ¬ Z.Br (r η) → ∃ γ ∈ G, γ ≠ 1 ∧ A.H γ η = η) ∧ ∀ v, p ^ (2 * Z.g (q v)) ≤ {γ ∈ G | A.V γ v = v}.ncard
def GenusGrowthRamifiedEdges : Prop := NodalCurveReduction.ForAllGraphQuotients fun _ Y _ _ A G Z q _ => (∀ η, ∃ γ ∈ G, γ ≠ 1 ∧ A.H γ η = η) → ∀ v, 0 < Y.dg v → 1 ≤ Y.g v ∧ (1 ≤ Z.g (q v) → 2 ≤ Y.g v)
def FlowOverEdgeExists : Prop := NodalCurveReduction.ForAllGraphQuotients fun _ Y _ _ A G Z _ r => (∀ η, ∃ γ ∈ G, A.V γ (Y.s η) = Y.s η ∧ A.H γ η ≠ η) → ∀ η, ∃ a : Y.H → ℚ, Y.HalfEdgeWeightCondition a ∧ a η ≠ 0 ∧ ∀ θ, a θ ≠ 0 → r θ = r η ∨ r θ = Z.ι (r η)
def G1L : Prop := NodalCurveReduction.ForAllBaseFields fun k _ => ∀ (p : ℕ) (X : NodalCurve k) (Γ : Type) [Group Γ], X.Ac Γ → X.G.IsConnectedGraph → (∀ v, 0 < X.G.dg v) → HasTwoElementaryLayers p Γ X.G.eu → (∀ η, ¬ X.G.Br η) ∧ ∀ v, 1 ≤ X.G.g v
def FixedPointElementsNodalImage : Prop := ForAllNodalCurvesWithForms fun k _ X h ω => ∀ (Γ : Type) [Group Γ] (A : X.Ac Γ) (ρ : Γ → Matrix (Fin h) (Fin h) k) F γ, NodalCurve.IsChowForm₂ ω F → (∀ γ i, A.F γ (ω i) = ∑ j, ρ γ j i • ω j) →
  (∀ η, A.H γ η = η → γ ∈ C.ProjectiveFixedPointElements ρ F) ∧ ((∀ v, 2 ≤ X.G.g v) → Odd (orderOf γ) → γ ∈ C.ProjectiveFixedPointElements ρ F → γ = 1 ∨ ∃ η, ∀ a : X.H → k, X.G.HalfEdgeWeightCondition a → a (A.H γ η) = 0 → a η = 0)
def NodalCurveFixedElements : Prop := ForAllNodalCurvesWithForms fun k _ X h ω => ∀ (p m : ℕ) (Γ Γ' : Type) [Group Γ] [Finite Γ] [Group Γ'] (φ : Γ →* Γ') (A : X.Ac Γ) (ρ : Γ → Matrix (Fin h) (Fin h) k) F, IsPGroup p Γ → Function.Surjective φ →
  IsElementaryAbelianQuotient p ⊥ φ.ker → Nat.card φ.ker = p ^ m → HasTwoElementaryLayers p Γ' (m - 2) → X.G.eu = p ^ m * (m - 2) → (∀ v, 0 < X.G.dg v) → NodalCurve.IsChowForm₂ ω F → (∀ γ i, A.F γ (ω i) = ∑ j, ρ γ j i • ω j) →
  ∀ γ ∈ C.ProjectiveFixedPointElements ρ F, γ = 1 ∨ ∃ η δ, A.H δ η = η ∧ φ δ = φ γ
def OfN : Prop := (FlowExistence → SharpCount₂) ∧ (NodalCurveReduction.CoveringStatement₂ → SharpCount → AuxiliaryGraphStatement → NodalCurveReduction.QuotientStatement → SharpCount₂ → GraphSumStatement → GenusGrowthRamifiedEdges → G1L) ∧ (NodalCurveReduction.FunctionAndNormValues₂ → NodalCurveReduction.DualisingSheafSections → FixedPointElementsNodalImage) ∧ (NodalCurveReduction.CoveringStatement₂ → NodalCurveReduction.QuotientStatement → SharpCount₂ → GenusGrowthRamifiedEdges → FlowOverEdgeExists → G1L → FixedPointElementsNodalImage → NodalCurveFixedElements)
end ProPGrothendieck.SurfaceActionLimitTower.J
