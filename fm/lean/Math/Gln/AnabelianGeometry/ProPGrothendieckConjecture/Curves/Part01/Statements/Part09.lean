import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter
def LayerWithFilledCusps.HasMarkedFilledCusps {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {M : IntermediateField (PadicAlgCl p) Ω} {h : Ge M →* Q} (l : LayerWithFilledCusps h) (𝓘 : Set (Set Q)) (a : ℕ) : Prop :=
  ∃ 𝓜 ⊆ 𝓘, l.q.ker.map l.O.toSubgroup.subtype = (Subgroup.normalClosure ((· ^ p ^ a) '' ⋃₀ 𝓜)).topologicalClosure
def FilledCuspLemma : Prop := ForAllCurveExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => (∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.HasMarkedFilledCusps 𝓘 a ∧ l.FilledLayerCondition ι j π) → GeometricExtensionCompatibility ι h j π
def E2 : Prop := ForAllCurveExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => (∃ᶠ a in atTop, ∃ l : LayerWithFilledCusps h, l.HasMarkedFilledCusps 𝓘 a ∧ l.MarkedLevelCondition ι j π) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
theorem e2_of (se : OneLevelConclusion) (tp : FilledCuspLemma) (d3 : D3) : E2 := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo me =>
  d3 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (tp p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo
    (me.mono fun _ o => o.imp fun l o => ⟨o.1, se p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo l o.2⟩))
end ProPGrothendieck.CurveTowers.A
