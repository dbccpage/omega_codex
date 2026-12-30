import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T
open Filter
section
variable {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {M : IntermediateField (PadicAlgCl p) Ω} {h : Ge M →* Q} (𝓘 𝓨 : Set (Set Q)) (H₀ : Set Q)
def IsCuspModifiedLevel (n : ℕ) (U : OpenSubgroup Q) (N : Subgroup Q) : Prop := ∃ 𝓕 𝓜 : Set (Set Q), ⋃₀ 𝓘 ⊆ U ∧ 𝓕 ∪ 𝓜 ⊆ 𝓘 ∧ (∀ u ∈ U, ∀ H, (H ∈ 𝓕 → MulAut.conj u '' H ∈ 𝓕) ∧ (H ∈ 𝓜 → MulAut.conj u '' H ∈ 𝓜)) ∧ Disjoint 𝓨 𝓕 ∧ H₀ ∉ 𝓕 ∧
  H₀ ∩ N ⊆ {1} ∧ N = (Subgroup.closure (⋃₀ 𝓕 ∪ (· ^ n) '' ⋃₀ 𝓜)).topologicalClosure
def GenusOneLevelCondition (l : A.LayerWithFilledCusps h) (a : ℕ) : Prop := ∃ U, l.O ≤ U ∧ IsCuspModifiedLevel 𝓘 𝓨 H₀ (p ^ a) U (l.q.ker.map l.O.toSubgroup.subtype)
end
def ForAllGenusOneCurves (R : ℕ → (_ _ _ : Prop) → Prop) : Prop := A.ForAllCurveExtensions fun p _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 _ _ j π => NumberField K → R p (A.G1 M) (A.CompletedCyclicLayersMotivic p 𝓘 j π) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π)
def GenusOneTheorem : Prop := ForAllGenusOneCurves fun _ f m c => f → (c ↔ m)
def GenusOneMotivicLemma : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllGenusOneCurves fun p f _ c => p = q → f → ¬ c
def GenusOneOrbitLemma : Prop := A.ForAllOpenCurves fun _ _ Ω Q _ _ _ _ _ M _ _ h 𝓘 => A.G1 M → ∀ T : Finset Ω, (∀ z ∈ T, z ∈ M) → ∃ H₀ ∈ 𝓘 \ {{1}}, ∀ 𝓨 : Set (Set Q), 𝓨.Finite → 𝓨 ⊆ 𝓘 \ {{1}} → ∃ᶠ a in atTop, ∃ l : A.LayerWithFilledCusps h, GenusOneLevelCondition 𝓘 𝓨 H₀ l a ∧ l.LevelOrbitCondition T
def GenusOneTuplesLemma : Prop := A.ForAllCurveExtensions fun _ _ _ _ _ Q _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 ι h j π => A.G1 M → ∀ H₀ ∈ 𝓘 \ {{1}}, (∀ 𝓨 : Set (Set Q), 𝓨.Finite → 𝓨 ⊆ 𝓘 \ {{1}} → ∃ᶠ a in atTop, ∃ l : A.LayerWithFilledCusps h, GenusOneLevelCondition 𝓘 𝓨 H₀ l a ∧ l.FilledLayerCondition ι j π) → GeometricExtensionCompatibility ι h j π
theorem gt_of (se : A.OneLevelConclusion) (d3 : A.D3) (tu : GenusOneTuplesLemma) (ob : GenusOneOrbitLemma) (ci : A.OrdinaryTailsGiveRigidCharacters) (cn : A.CharacterAuxStatement) : GenusOneTheorem := fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo n g =>
  ⟨cn p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo n, fun m => (ci p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo m).elim fun T t => (ob p Ω Q M C r x h 𝓘 hp fe mc g T t.1).elim fun H₀ o₀ =>
    d3 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo (tu p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo g H₀ o₀.1 fun 𝓨 y y' => (o₀.2 𝓨 y y').mono fun _ o =>
      o.imp fun l o => ⟨o.1, se p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo l (t.2 l o.2)⟩)⟩
theorem gm_of (om : A.OrdinaryMotivicLemma) : GenusOneMotivicLemma := fun q hq h2 H => om q hq h2 fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo n pq g =>
  H p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo n pq g.1
end ProPGrothendieck.CurveTowers.T
