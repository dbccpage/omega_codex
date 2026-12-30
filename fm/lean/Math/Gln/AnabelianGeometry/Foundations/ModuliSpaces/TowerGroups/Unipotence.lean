import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.InertiaCondition
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {k k' : Type} [Field k] [Field k'] {n : ℕ} (l : ℕ) (X : Cu k n) (X' : Cu k' n)
abbrev Cu.T : IntermediateField X.L X.A := twT k X.L X.A l (Set.range X.S)
abbrev Cu.TowerGroup₂ : Type := towerGaloisGroup₂ k X.L X.A l (Set.range X.S)
def Eqv (φ : X.A ≃+* X.A) (φ' : X'.A ≃+* X'.A) : Prop := ∀ τ : TestDatum l n, τ.b = 0 → τ.r = 0 → cnt X τ 1 φ = cnt X' τ 1 φ'
def IsTowerLift₂ (φ : X.A ≃+* X.A) (ψ : X.T l ≃+* X.T l) : Prop := ∀ x : X.L, ((ψ (algebraMap X.L _ x) : X.T l) : X.A) = φ (algebraMap _ _ x)
def PreservesLabels (al : X.TowerGroup₂ l ≃ₜ* X'.TowerGroup₂ l) : Prop := ∀ i, ∃ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L {X.S i} _ W.1 ∧
  ∃ W' : towerPlace k' X'.L X'.A l (Set.range X'.S), twOverSet k' X'.L {X'.S i} _ W'.1 ∧ (twStab W).map al.toMulEquiv.toMonoidHom = twStab W'
def OuterActionsMatch (φ : X.A ≃+* X.A) (φ' : X'.A ≃+* X'.A) : Prop := ∃ (ψ : _) (ψ' : _) (al : X.TowerGroup₂ l ≃ₜ* X'.TowerGroup₂ l), IsTowerLift₂ l X φ ψ ∧ IsTowerLift₂ l X' φ' ψ' ∧
  PreservesLabels l X X' al ∧ ∀ σ σ', twIsConj ψ σ σ' → twIsConj ψ' (al σ) (al σ')
def H2 (P : ∀ (p l g n : ℕ) (k k' : Type) [Field k] [Field k'] (X : Cu k n) (X' : Cu k' n) (_ : k ≃+* k) (_ : k' ≃+* k')
    (_ : X.A ≃+* X.A) (_ : X'.A ≃+* X'.A), Prop) : Prop :=
  ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → 2 ≤ n → ∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k']
    [CharP k p] [CharP k' p] (X : Cu k n) (X' : Cu k' n), IsHyperbolicCurveData k X.L X.A g X.S → IsHyperbolicCurveData k' X'.L X'.A g X'.S →
    ∀ (z : k ≃+* k) (z' : k' ≃+* k') φ φ', X.FixesLabelledPlacesOver φ z → X'.FixesLabelledPlacesOver φ' z' → P p l g n k k' X X' z z' φ φ'
def E0 : Prop := H2 fun _ l _ _ k _ _ _ X _ _ _ φ _ => (∃ ψ : X.T l ≃+* X.T l, ∀ y, ((ψ y : X.T l) : X.A) = φ y) ∧
  (∀ j, IsOpen (FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j : Set (X.TowerGroup₂ l))) ∧ (∀ σ : X.TowerGroup₂ l, (∀ j, σ ∈ FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j) → σ = 1) ∧
  ∃ rs : X.G →* X.TowerGroup₂ l, Continuous rs ∧ Function.Surjective rs ∧ (∀ σ y, ((rs σ y : X.T l) : X.A) = σ y) ∧
    (∀ V, rs '' X.Can 1 1 V = {σ | ∃ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L {V} _ W.1 ∧ σ ∈ twStab W}) ∧
    ∀ N : Subgroup X.G, N.Normal → IsOpen (N : Set X.G) → (∃ a, N.index = l ^ a) →
      (rs.ker ≤ N ↔ ∀ V ∉ Set.range X.S, X.Can 1 1 V ⊆ N)
def E1 : Prop := H2 fun _ l _ _ _ _ _ _ X X' _ _ φ φ' => OuterActionsMatch l X X' φ φ' → Eqv l X X' φ φ'
def E2 : Prop := H2 fun p l _ _ k k' _ _ X X' z z' φ φ' => ∀ d, 1 ≤ d → (∀ a (c : k), c ^ l ^ a = 1 → z c = c ^ p ^ d) →
  (∀ a (c : k'), c ^ l ^ a = 1 → z' c = c ^ p ^ d) → Eqv l X X' φ φ' → ∃ M, 1 ≤ M ∧ OuterActionsMatch l X X' (φ ^ M) (φ' ^ M)
def E3 : Prop := H2 fun p l g _ k k' _ _ X X' z _ φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → X'.IsFrobeniusOfExponent₂ (p ^ d) φ' →
  (∀ a (c : k), c ^ l ^ a = 1 → z c = c ^ p ^ d) → (∀ x : X.L, {y | ∃ m : ℕ, (⇑φ)^[m] (algebraMap X.L X.A x) = y}.Finite) →
  OuterActionsMatch l X X' φ φ' → HasCurveCyclicQuotientCounts k X.L X.A l g X.S ∧ ∀ O : ValuationSubring k, (∀ c, z c ∈ O ↔ c ∈ O) → InO k X.L X.A l X.S O
def E4 : Prop := H2 fun p l _ _ k k' _ _ X X' _ _ φ φ' => PadicSections.V.IsAlgebraicOverFiniteField k → PadicSections.V.IsAlgebraicOverFiniteField k' → ∀ d, 1 ≤ d → X.IsFrobeniusOfExponent₂ (p ^ d) φ →
  X'.IsFrobeniusOfExponent₂ (p ^ d) φ' → Eqv l X X' φ φ' → ∃ (s : k ≃+* k') (θ : X.L ≃+* X'.L), IsLabelledHomOver X X' s θ
def E5 : Prop := H2 fun _ l _ n k _ _ _ X _ _ _ _ _ => ∃ τ₁ : TestDatum l n, τ₁.b = 0 ∧ τ₁.r = 0 ∧ ∀ τ : TestDatum l n, τ.b = 0 → τ.r = 0 →
  ∃ a, ∀ (z : k ≃+* k) φ, X.FixesLabelledPlacesOver φ z → cnt X τ₁ 1 φ = cnt X τ₁ 1 1 → cnt X τ 1 (φ ^ l ^ a) = cnt X τ 1 1


end
end LabelledCurveModuli
end G
end PadicSections
